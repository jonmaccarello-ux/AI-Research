// w1.rs - exhaustive search for d-regular graphs on n vertices with diameter <= 3.
// Written from scratch (g5..g9 were not consulted). Method:
//  * M = d^3-d^2+d+1 non-backtracking walks of length <=3 leave every vertex, so the redundancy
//    r(v) = (#walks) - |ball_3(v)| never decreases when edges are added and must end at exactly M-n = f.
//  * cand[x] = vertices that may still be joined to x (monotone decreasing along a branch).
//  * Propagation: exact single-edge redundancy test; degree feasibility / forced edges;
//    for u with u and all neighbours saturated, every uncovered w needs a new edge into sphere_2(u).
//  * Branching on the least number of options (dynamic), include / exclude.
//  * Phase 1 expands vertex by vertex with isomorph rejection (states merged only if an explicit
//    relabelling gives the same adjacency matrix, compared by a 128-bit hash). Phase 2 is plain DFS.
// Usage: w1 n d case threads frontier_target [maxprint]
//   case: any5  (girth>=5, no root assumption)     any4 (triangle-free, no root assumption)
//         p0    (girth>=6)                          p1  (girth>=5, every vertex on <=1 pentagon, root on one)
//         p2    (girth>=5, root on >=2 pentagons)   c4  (triangle-free, root on a 4-cycle)
use std::collections::{HashMap, HashSet};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const N: usize = 56;
#[derive(Clone, Copy)]
struct Cfg { n: usize, d: u32, f: i32, plim: i32, girth: u32, all: u64 }
#[derive(Clone)]
struct St { adj: [u64; N], cand: [u64; N] }
struct Info { b2: [u64; N], b3: [u64; N], r: [i32; N], p: [i32; N], free: u64 }

macro_rules! bits { ($m:expr, $i:ident, $b:block) => {{ let mut mm: u64 = $m; while mm != 0 { let $i = mm.trailing_zeros() as usize; mm &= mm - 1; $b } }}; }

fn info(c: &Cfg, s: &St, o: &mut Info) -> bool {
    let n = c.n;
    let mut dg = [0i32; N];
    o.free = 0;
    for v in 0..n { dg[v] = s.adj[v].count_ones() as i32; if dg[v] < c.d as i32 { o.free |= 1 << v } }
    let mut s1 = [0i32; N];
    for v in 0..n { let mut b = (1u64 << v) | s.adj[v]; let mut t = 0; bits!(s.adj[v], a, { b |= s.adj[a]; t += dg[a] - 1; }); o.b2[v] = b; s1[v] = t; }
    for v in 0..n {
        let mut b = o.b2[v]; let mut w = 1 + dg[v];
        bits!(s.adj[v], a, { b |= o.b2[a]; w += dg[a] - 1 + s1[a] - (dg[v] - 1); });
        o.b3[v] = b; o.r[v] = w - b.count_ones() as i32;
        if o.r[v] > c.f { return false }
    }
    if c.plim < 90 && c.plim > 0 {
        for v in 0..n {
            let s2 = o.b2[v] & !s.adj[v] & !(1 << v); let mut t = 0;
            bits!(s2, b, { t += (s.adj[b] & s2).count_ones() as i32; });
            o.p[v] = t / 2; if o.p[v] > c.plim { return false }
        }
    }
    true
}
// exact redundancy test for adding xy when dist(x,y) >= 4
#[inline(always)]
fn ok_edge(c: &Cfg, s: &St, o: &Info, x: usize, y: usize) -> bool {
    let f = c.f; let (bx, by) = (1u64 << x, 1u64 << y);
    if o.r[x] + (o.b2[y] & o.b3[x]).count_ones() as i32 > f { return false }
    if o.r[y] + (o.b2[x] & o.b3[y]).count_ones() as i32 > f { return false }
    let mid = o.b2[x] & o.b2[y];
    if mid != 0 {
        if c.plim == 0 { return false }
        if c.plim < 90 {
            if mid.count_ones() as i32 > c.plim || o.p[x] + 1 > c.plim || o.p[y] + 1 > c.plim { return false }
            let mut bad = false; bits!(mid, m, { if o.p[m] + 1 > c.plim { bad = true } }); if bad { return false }
        }
    }
    let (nx, ny) = (s.adj[x] | bx, s.adj[y] | by);
    let mut good = true;
    bits!(s.adj[x], a, { if o.r[a] + (ny & o.b3[a]).count_ones() as i32 > f { good = false; }
        bits!(s.adj[a] & !bx, b, { let i = ((o.b3[b] >> y) & 1) as i32 + ((o.b2[y] >> b) & 1) as i32; if o.r[b] + i > f { good = false; } }); });
    if !good { return false }
    bits!(s.adj[y], a, { if o.r[a] + (nx & o.b3[a]).count_ones() as i32 > f { good = false; }
        bits!(s.adj[a] & !by, b, { let i = ((o.b3[b] >> x) & 1) as i32 + ((o.b2[x] >> b) & 1) as i32; if o.r[b] + i > f { good = false; } }); });
    good
}
#[inline(always)]
fn add(s: &mut St, x: usize, y: usize) { s.adj[x] |= 1 << y; s.adj[y] |= 1 << x; s.cand[x] &= !(1 << y); s.cand[y] &= !(1 << x); }
#[inline(always)]
fn forbid(s: &mut St, x: usize, y: usize) { s.cand[x] &= !(1 << y); s.cand[y] &= !(1 << x); }

enum Res { Dead, Done, Branch(usize, usize) }
// closes the state under the propagation rules; look = apply the coverage look-ahead
fn propagate(c: &Cfg, s: &mut St, o: &mut Info) -> Res {
    let n = c.n; let d = c.d;
    loop {
        if !info(c, s, o) { return Res::Dead }
        if o.free == 0 { for v in 0..n { if o.b3[v] != c.all { return Res::Dead } } return Res::Done }
        for x in 0..n { if (o.free >> x) & 1 == 0 { s.cand[x] = 0 } else { s.cand[x] &= o.free & !(if c.girth >= 5 { o.b3[x] } else { o.b2[x] }) } }
        for x in 0..n {
            let hi = s.cand[x] & !((2u64 << x).wrapping_sub(1));
            bits!(hi, y, { if (s.cand[y] >> x) & 1 == 0 { s.cand[x] &= !(1 << y); }
                else if (o.b3[x] >> y) & 1 == 0 && !ok_edge(c, s, o, x, y) { forbid(s, x, y); } });
            // symmetric cleanup for lower indices
            bits!(s.cand[x] & ((1u64 << x) - 1), y, { if (s.cand[y] >> x) & 1 == 0 { s.cand[x] &= !(1 << y); } });
        }
        let mut force: Option<(usize, usize)> = None;
        let mut best = 1000i32; let mut be = (0, 0);
        let mut dead = false;
        bits!(o.free, x, {
            let m = d as i32 - s.adj[x].count_ones() as i32; let k = s.cand[x].count_ones() as i32;
            if k < m { dead = true; }
            else if k == m { if force.is_none() { force = Some((x, s.cand[x].trailing_zeros() as usize)); } }
            else { let sc = 1 + k - m; if sc < best { best = sc; be = (x, s.cand[x].trailing_zeros() as usize); } }
        });
        if dead { return Res::Dead }
        // coverage
        let mut p1 = [0u64; N]; let mut q2 = [0u64; N];
        for v in 0..n { p1[v] = s.adj[v] | s.cand[v]; }
        for v in 0..n { let mut b = p1[v] | (1 << v); bits!(p1[v], a, { b |= p1[a]; }); q2[v] = b; }
        for u in 0..n {
            if (o.free >> u) & 1 != 0 { continue }
            let un = c.all & !o.b3[u]; if un == 0 { continue }
            let mut pr = 0u64; bits!(s.adj[u], a, { pr |= q2[a]; });
            if un & !pr != 0 { return Res::Dead }
            if s.adj[u] & o.free != 0 { continue }
            let s2 = o.b2[u] & !s.adj[u] & !(1 << u);
            let mut w0 = un;
            while w0 != 0 {
                let w = w0.trailing_zeros() as usize; w0 &= w0 - 1;
                let op = s.cand[w] & s2; let k = op.count_ones() as i32;
                if k == 0 { return Res::Dead }
                if k == 1 { force = Some((w, op.trailing_zeros() as usize)); break }
                if k <= best { best = k; be = (w, op.trailing_zeros() as usize); }
            }
        }
        if let Some((x, y)) = force { add(s, x, y); continue }
        return Res::Branch(be.0, be.1);
    }
}

// ---------- canonical labelling (merging is sound even if the search is truncated) ----------
#[inline(always)]
fn mix(mut z: u64) -> u64 { z = z.wrapping_add(0x9E3779B97F4A7C15); z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
fn refine(n: usize, adj: &[u64; N], col: &mut [u64; N]) -> usize {
    let mut k = 0;
    loop {
        let mut nc = [0u64; N];
        for v in 0..n { let mut t = 0u64; bits!(adj[v], a, { t = t.wrapping_add(mix(col[a] ^ 0x51ED270B)); }); nc[v] = mix(col[v].wrapping_mul(3).wrapping_add(mix(t))); }
        let mut q: Vec<u64> = nc[..n].to_vec(); q.sort_unstable(); q.dedup();
        for v in 0..n { col[v] = nc[v]; }
        if q.len() == k { return k } k = q.len(); if k == n { return k }
    }
}
fn cert(n: usize, adj: &[u64; N], col: &[u64; N]) -> (u64, u64) {
    let mut ord: Vec<usize> = (0..n).collect(); ord.sort_by_key(|&v| col[v]);
    let mut pos = [0usize; N]; for (i, &v) in ord.iter().enumerate() { pos[v] = i }
    let (mut h1, mut h2) = (0x1234567u64, 0xABCDEF89u64);
    for &v in &ord { let mut m = 0u64; bits!(adj[v], a, { m |= 1 << pos[a]; }); h1 = mix(h1 ^ m); h2 = mix(h2.rotate_left(17).wrapping_mul(0xD6E8FEB86659FD93) ^ m.wrapping_mul(0xA0761D6478BD642F)); }
    (h1, h2)
}
fn canon_rec(n: usize, adj: &[u64; N], col: [u64; N], k: usize, best: &mut Option<(u64, u64)>, left: &mut i32) {
    if *left <= 0 { return }
    if k == n { *left -= 1; let c = cert(n, adj, &col); if best.map_or(true, |b| c < b) { *best = Some(c) } return }
    let mut cnt: HashMap<u64, u32> = HashMap::with_capacity(n);
    for v in 0..n { *cnt.entry(col[v]).or_insert(0) += 1 }
    let (_, tc) = cnt.iter().filter(|(_, &m)| m > 1).map(|(&h, &m)| (m, h)).min().unwrap();
    let mut seen: Vec<u64> = vec![]; let mut br: Vec<(u64, [u64; N], usize)> = vec![];
    for v in 0..n { if col[v] == tc && !seen.contains(&adj[v]) {
        seen.push(adj[v]); let mut c2 = col; c2[v] = mix(c2[v] ^ 0xDEADBEEF); let k2 = refine(n, adj, &mut c2);
        let mut q: Vec<u64> = c2[..n].to_vec(); q.sort_unstable(); let mut h = 0; for x in q { h = mix(h ^ x) } br.push((h, c2, k2)); } }
    let mn = br.iter().map(|b| b.0).min().unwrap();
    for (h, c2, k2) in br { if h == mn { canon_rec(n, adj, c2, k2, best, left) } }
}
fn canon(n: usize, adj: &[u64; N]) -> (u64, u64) {
    let mut col = [7u64; N]; let k = refine(n, adj, &mut col); let mut b = None; let mut left = 48; canon_rec(n, adj, col, k, &mut b, &mut left); b.unwrap()
}

fn fresh_state(c: &Cfg, edges: &[(usize, usize)]) -> St {
    let mut s = St { adj: [0; N], cand: [0; N] };
    for v in 0..c.n { s.cand[v] = c.all & !(1 << v) }
    for &(x, y) in edges { add(&mut s, x, y) } s
}
fn full_cand(c: &Cfg, adj: &[u64; N]) -> St { let mut s = St { adj: *adj, cand: [0; N] }; for v in 0..c.n { s.cand[v] = c.all & !(1 << v) & !adj[v] } s }

// all ways to complete vertex x
fn complete(c: &Cfg, s: &St, x: usize, out: &mut Vec<[u64; N]>, nodes: &mut u64) {
    let mut s = s.clone(); let mut o = Info { b2: [0; N], b3: [0; N], r: [0; N], p: [0; N], free: 0 };
    loop {
        *nodes += 1;
        match propagate(c, &mut s, &mut o) { Res::Dead => return, Res::Done => { out.push(s.adj); return } _ => {} }
        if (o.free >> x) & 1 == 0 { out.push(s.adj); return }
        let mut fr = 0u64; for v in 0..c.n { if s.adj[v] == 0 { fr |= 1 << v } }
        let nonfresh = s.cand[x] & !fr;
        if nonfresh != 0 { let y = nonfresh.trailing_zeros() as usize; let mut t = s.clone(); add(&mut t, x, y); complete(c, &t, x, out, nodes); forbid(&mut s, x, y); }
        else { // only fresh (interchangeable) vertices are left: take the lowest one
            let g = s.cand[x] & fr; if g == 0 { return } add(&mut s, x, g.trailing_zeros() as usize); }
    }
}
fn pick_vertex(c: &Cfg, adj: &[u64; N]) -> Option<usize> {
    let mut s = full_cand(c, adj); let mut o = Info { b2: [0; N], b3: [0; N], r: [0; N], p: [0; N], free: 0 };
    if let Res::Dead = propagate(c, &mut s, &mut o) { return None }
    let mut fr = 0u64; for v in 0..c.n { if s.adj[v] == 0 { fr |= 1 << v } }
    let mut best = (f64::MAX, 0usize);
    bits!(o.free & !fr, x, {
        let m = c.d as i32 - s.adj[x].count_ones() as i32; let nf = (s.cand[x] & !fr).count_ones() as i32; let q = (s.cand[x] & fr).count_ones() as i32;
        let mut t = 0.0; for j in 0..=m { if m - j <= q { let mut b = 1.0; for i in 0..j { b *= (nf - i) as f64 / (i + 1) as f64 } t += b.max(0.0) } }
        if t < best.0 { best = (t, x); }
    });
    if best.0 == f64::MAX { None } else { Some(best.1) }
}
fn dfs(c: &Cfg, mut s: St, nodes: &mut u64, sols: &mut Vec<[u64; N]>) {
    let mut o = Info { b2: [0; N], b3: [0; N], r: [0; N], p: [0; N], free: 0 };
    loop {
        *nodes += 1;
        match propagate(c, &mut s, &mut o) {
            Res::Dead => return,
            Res::Done => { sols.push(s.adj); return }
            Res::Branch(x, y) => { let mut t = s.clone(); add(&mut t, x, y); dfs(c, t, nodes, sols); forbid(&mut s, x, y); }
        }
    }
}
fn par<T: Send + Sync, R: Send>(items: &[T], th: usize, f: impl Fn(&T, &mut Vec<R>, &mut u64) + Sync, tick: Option<&str>) -> (Vec<R>, u64) {
    let ix = AtomicUsize::new(0); let out = Mutex::new(Vec::new()); let tot = AtomicU64::new(0); let t0 = Instant::now(); let last = AtomicU64::new(0);
    std::thread::scope(|sc| { for _ in 0..th { std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, || {
        let mut loc = vec![]; loop { let i = ix.fetch_add(1, Ordering::Relaxed); if i >= items.len() { break } let mut nd = 0; f(&items[i], &mut loc, &mut nd); let t = tot.fetch_add(nd, Ordering::Relaxed) + nd;
            if let Some(m) = tick { let s = t0.elapsed().as_secs() / 10; if last.fetch_max(s, Ordering::Relaxed) < s { eprintln!("  {} item {}/{} nodes {} sols(thread) {} {:.0}s", m, i, items.len(), t, loc.len(), t0.elapsed().as_secs_f64()) } } }
        out.lock().unwrap().extend(loc); }).unwrap(); } });
    (out.into_inner().unwrap(), tot.load(Ordering::Relaxed))
}
fn dedupe(c: &Cfg, v: Vec<[u64; N]>, th: usize) -> Vec<[u64; N]> {
    let (k, _) = par(&v, th, |a, o, _| o.push((canon(c.n, a), *a)), None); let mut seen = HashSet::new(); let mut r = vec![]; for (h, a) in k { if seen.insert(h) { r.push(a) } } r
}
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let n: usize = a[1].parse().unwrap(); let d: u32 = a[2].parse().unwrap(); let case = a[3].as_str(); let th: usize = a[4].parse().unwrap(); let target: usize = a[5].parse().unwrap();
    let frac: f64 = a.get(6).map_or(1.0, |x| x.parse().unwrap()); // <1: sample this share of the frontier (timing only)
    let dd = d as i32; let f = dd * dd * dd - dd * dd + dd + 1 - n as i32; assert!(n <= N && f >= 0);
    let (plim, girth) = match case { "any5" => (99, 5), "any4" => (99, 4), "p0" => (0, 6), "p1" => (1, 5), "p2" => (99, 5), "c4" => (99, 4), _ => panic!() };
    let c = Cfg { n, d, f, plim, girth, all: if n == 64 { !0 } else { (1u64 << n) - 1 } };
    let t0 = Instant::now(); let k = d as usize;
    // start states
    let mut start: Vec<[u64; N]> = vec![];
    if case == "c4" { let mut e = vec![(0, 1), (1, 2), (2, 3), (3, 0)]; for i in 0..k - 2 { e.push((0, 4 + i)) } start.push(fresh_state(&c, &e).adj); }
    else if case == "p1" || case == "p2" || case == "p0" {
        let mut e: Vec<(usize, usize)> = (1..=k).map(|i| (0, i)).collect(); let q = k - 1; for i in 0..k { for j in 0..q { e.push((1 + i, 1 + k + i * q + j)) } }
        let l2: Vec<usize> = (1 + k..1 + k + k * q).collect(); let br = |v: usize| (v - 1 - k) / q; let mut pairs = vec![]; for &x in &l2 { for &y in &l2 { if x < y && br(x) != br(y) { pairs.push((x, y)) } } }
        let tryp = |ex: &[(usize, usize)], st: &mut Vec<[u64; N]>| { let mut e2 = e.clone(); e2.extend_from_slice(ex); let s = fresh_state(&c, &e2); let mut o = Info { b2: [0; N], b3: [0; N], r: [0; N], p: [0; N], free: 0 };
            // reject shorter cycles among the starting edges
            for &(x, y) in ex { let mut t = s.adj; t[x] &= !(1 << y); t[y] &= !(1 << x); let mut b = 1u64 << x; for _ in 0..3 { let mut z = b; bits!(b, u, { z |= t[u]; }); b = z } if (b >> y) & 1 == 1 { return } }
            if info(&c, &s, &mut o) { st.push(s.adj) } };
        if case == "p0" { tryp(&[], &mut start) } else if case == "p1" { for &p in &pairs { tryp(&[p], &mut start) } } else { for i in 0..pairs.len() { for j in i + 1..pairs.len() { tryp(&[pairs[i], pairs[j]], &mut start) } } }
    } else { let e: Vec<(usize, usize)> = (1..=k).map(|i| (0, i)).collect(); start.push(fresh_state(&c, &e).adj) }
    let mut fr = dedupe(&c, start, th); let mut sols: Vec<[u64; N]> = vec![]; let mut nodes = 0u64;
    println!("n={} d={} f={} case={} start states {}", n, d, f, case, fr.len());
    let mut lvl = 0;
    while !fr.is_empty() && fr.len() < target {
        lvl += 1;
        let (ch, nd) = par(&fr, th, |s, o, nd| { if let Some(x) = pick_vertex(&c, s) { complete(&c, &full_cand(&c, s), x, o, nd) } else { let mut st = full_cand(&c, s); let mut i = Info { b2: [0; N], b3: [0; N], r: [0; N], p: [0; N], free: 0 }; if let Res::Done = propagate(&c, &mut st, &mut i) { o.push(st.adj) } } }, None);
        nodes += nd; let raw = ch.len(); let u = dedupe(&c, ch, th);
        let (done, rest): (Vec<_>, Vec<_>) = u.into_iter().partition(|s| (0..n).all(|v| s[v].count_ones() == d)); sols.extend(done); fr = rest;
        eprintln!(" level {} raw {} classes {} complete {} nodes {} {:.1}s", lvl, raw, fr.len(), sols.len(), nodes, t0.elapsed().as_secs_f64());
    }
    let nf = fr.len();
    if frac < 1.0 { let step = (1.0 / frac) as usize; fr = fr.into_iter().enumerate().filter(|(i, _)| (i.wrapping_mul(7919)) % step == 0).map(|x| x.1).collect(); }
    let (s2, nd) = par(&fr, th, |s, o, nd| dfs(&c, full_cand(&c, s), nd, o), Some("dfs")); nodes += nd;
    let raw = s2.len(); sols.extend(s2); let sols = dedupe(&c, sols, th);
    for s in &sols { // independent final check: plain BFS from every vertex
        for v in 0..n { assert!(s[v].count_ones() == d && (s[v] >> v) & 1 == 0); let mut b = 1u64 << v; for _ in 0..3 { let mut z = b; bits!(b, u, { z |= s[u]; }); b = z } assert!(b == c.all); } }
    println!("RESULT n={} d={} case={} frontier {} searched {} nodes {} raw {} graphs {} time {:.1}s{}", n, d, case, nf, fr.len(), nodes, raw, sols.len(), t0.elapsed().as_secs_f64(), if frac < 1.0 { "  (SAMPLE, NOT A PROOF)" } else { "" });
}
