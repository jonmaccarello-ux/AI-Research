// ddx.rs - independent exhaustive search for d-regular graphs of diameter <=3 on n vertices.
// Generic in n,d (n<=56). No external crates.
use std::collections::{BTreeMap, HashMap};
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const N: usize = 56;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind { Any, Tri, Quad, Pent } // no assumption | has triangle | no triangle, has C4 | girth>=5

#[derive(Clone, Copy, Debug)]
struct Cfg {
    n: usize,
    d: usize,
    rmax: u32,
    kind: Kind,
    pm: u8, // Pent only: every vertex on <=pm pentagons, root on exactly pm
    wm: u8, // Pent only: 0 = unrestricted, else every pair has <=wm walks (len<=3), root attains wm
    root: bool, // apply the root condition (extremal root); false = arbitrary root
    all: u64,
}

#[derive(Clone)]
struct St {
    adj: [u64; N],
    cand: [u64; N],
    n2: [u64; N],
    reach: [u64; N],
    m2: [u64; N],
    m3: [u64; N],
    r: [u8; N],
    deg: [u8; N],
    p: [u8; N],
    sat: u64,
}

// scratch used only by the slow generic walk counter (girth 3/4 classes and cross-checks)
struct Gen { w: [[u8; N]; N], r: [i32; N] }
impl Gen { fn new() -> Gen { Gen { w: [[0; N]; N], r: [0; N] } } }

#[inline(always)]
fn bit(i: usize) -> u64 { 1u64 << i }
struct Bits(u64);
impl Iterator for Bits {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> {
        if self.0 == 0 { None } else { let i = self.0.trailing_zeros() as usize; self.0 &= self.0 - 1; Some(i) }
    }
}
#[inline(always)]
fn pc(x: u64) -> u32 { x.count_ones() }

fn moore(d: usize) -> usize { 1 + d + d * (d - 1) + d * (d - 1) * (d - 1) }

fn classes(n: usize, d: usize) -> Vec<Cfg> {
    let m = moore(d);
    let mut v = vec![];
    if n > m { return v; }
    let rmax = (m - n) as u32;
    let all = if n == 64 { !0 } else { bit(n) - 1 };
    let b = Cfg { n, d, rmax, kind: Kind::Tri, pm: 0, wm: 0, root: true, all };
    // a triangle costs 2d, a 4-cycle costs d+1 at each of its vertices
    if rmax as usize >= 2 * d { v.push(b); }
    if rmax as usize >= d + 1 { v.push(Cfg { kind: Kind::Quad, ..b }); }
    let mut pm = (rmax / 2) as i32;
    while pm >= 1 { v.push(Cfg { kind: Kind::Pent, pm: pm as u8, wm: 0, ..b }); pm -= 1; }
    if rmax == 0 { v.push(Cfg { kind: Kind::Pent, pm: 0, wm: 1, ..b }); }
    else {
        for wm in (2..=d).rev() {
            if wm as u32 - 1 <= rmax { v.push(Cfg { kind: Kind::Pent, pm: 0, wm: wm as u8, ..b }); }
        }
    }
    v
}
// single class, arbitrary root, no girth assumption, slow counting only
fn class_any(n: usize, d: usize) -> Cfg { Cfg { n, d, rmax: (moore(d) - n) as u32, kind: Kind::Any, pm: 0, wm: 0, root: false, all: bit(n) - 1 } }
// all girth>=5 graphs in one class, arbitrary root
fn class_pany(n: usize, d: usize) -> Cfg { let r = (moore(d) - n) as u32; Cfg { n, d, rmax: r, kind: Kind::Pent, pm: (r / 2) as u8, wm: 0, root: false, all: bit(n) - 1 } }
fn cname(c: &Cfg) -> String {
    match c.kind { Kind::Any => "any".into(), Kind::Pent if !c.root => "pany".into(), Kind::Tri => "tri".into(), Kind::Quad => "quad".into(), Kind::Pent => format!("p{}w{}", c.pm, c.wm) }
}

// ---------- slow generic counting ----------
// all non-backtracking walks of length <=3 from every vertex, from scratch
fn gen_recompute(cfg: &Cfg, st: &mut St, g: &mut Gen) -> bool {
    let n = cfg.n;
    let mut ok = true;
    for v in 0..n {
        let row = &mut g.w[v];
        for x in row.iter_mut() { *x = 0; }
        row[v] = 1;
        let mut n2 = 0u64;
        for a in Bits(st.adj[v]) {
            row[a] += 1;
            for b in Bits(st.adj[a] & !bit(v)) {
                row[b] += 1;
                n2 |= bit(b);
                for c in Bits(st.adj[b] & !bit(a)) { row[c] += 1; }
            }
        }
        let mut reach = 0u64; let mut tot = 0i32;
        for u in 0..n { if row[u] > 0 { reach |= bit(u); tot += row[u] as i32; } }
        g.r[v] = tot - pc(reach) as i32;
        if g.r[v] > cfg.rmax as i32 { ok = false; }
        st.n2[v] = n2; st.reach[v] = reach; st.r[v] = g.r[v].min(255) as u8;
    }
    ok
}
// would adding u-w push any r above the limit?  (tentative increments, rolled back)
fn gen_check(cfg: &Cfg, st: &St, g: &mut Gen, u: usize, w: usize) -> bool {
    if (cfg.kind == Kind::Quad || cfg.kind == Kind::Pent) && st.adj[u] & st.adj[w] != 0 { return false; }
    if cfg.kind == Kind::Pent && st.reach[u] & bit(w) != 0 { return false; }
    let mut xs = [(0u8, 0u8); 32]; let mut nx = 0;
    let mut ys = [(0u8, 0u8); 32]; let mut ny = 0;
    xs[nx] = (u as u8, 0); nx += 1;
    for a in Bits(st.adj[u]) { xs[nx] = (a as u8, 1); nx += 1; for b in Bits(st.adj[a] & !bit(u)) { xs[nx] = (b as u8, 2); nx += 1; } }
    ys[ny] = (w as u8, 0); ny += 1;
    for a in Bits(st.adj[w]) { ys[ny] = (a as u8, 1); ny += 1; for b in Bits(st.adj[a] & !bit(w)) { ys[ny] = (b as u8, 2); ny += 1; } }
    let lim = cfg.rmax as i32;
    let mut ok = true;
    let mut log = [(0u8, 0u8); 128]; let mut nl = 0;
    'o: for i in 0..nx { for j in 0..ny {
        if xs[i].1 + ys[j].1 > 2 { continue; }
        let (x, y) = (xs[i].0 as usize, ys[j].0 as usize);
        if g.w[x][y] > 0 { g.r[x] += 1; if g.r[x] > lim { ok = false; } }
        g.w[x][y] += 1;
        if g.w[y][x] > 0 { g.r[y] += 1; if g.r[y] > lim { ok = false; } }
        g.w[y][x] += 1;
        log[nl] = (x as u8, y as u8); nl += 1;
        if !ok { break 'o; }
    } }
    for k in (0..nl).rev() {
        let (x, y) = (log[k].0 as usize, log[k].1 as usize);
        g.w[y][x] -= 1; if g.w[y][x] > 0 { g.r[y] -= 1; }
        g.w[x][y] -= 1; if g.w[x][y] > 0 { g.r[x] -= 1; }
    }
    ok
}

// ---------- fast bitset version, valid when girth>=5 ----------
struct Masks { full: u64, full1: u64 }
fn masks(cfg: &Cfg, st: &St) -> Masks {
    let mut full = 0; let mut full1 = 0;
    for v in 0..cfg.n {
        if st.r[v] as u32 >= cfg.rmax { full |= bit(v); }
        if st.r[v] as u32 + 1 >= cfg.rmax { full1 |= bit(v); }
    }
    Masks { full, full1 }
}
#[inline]
fn fast_check(cfg: &Cfg, st: &St, mk: &Masks, u: usize, w: usize) -> bool {
    if st.reach[u] & bit(w) != 0 { return false; }
    let (n2u, n2w) = (st.n2[u], st.n2[w]);
    let (ru, rw) = (st.reach[u], st.reach[w]);
    if ((n2u & rw) | (n2w & ru)) & mk.full != 0 { return false; }
    let pen = n2u & n2w;
    if pen & mk.full1 != 0 { return false; }
    let b1u = st.adj[u] | bit(u); let b1w = st.adj[w] | bit(w);
    let b2u = b1u | n2u; let b2w = b1w | n2w;
    if st.r[u] as u32 + pc(b2w & ru) > cfg.rmax { return false; }
    if st.r[w] as u32 + pc(b2u & rw) > cfg.rmax { return false; }
    for x in Bits(st.adj[u]) { if st.r[x] as u32 + pc(b1w & st.reach[x]) > cfg.rmax { return false; } }
    for x in Bits(st.adj[w]) { if st.r[x] as u32 + pc(b1u & st.reach[x]) > cfg.rmax { return false; } }
    if pen != 0 {
        if cfg.pm == 0 { return false; }
        let mut inc = [0u8; N];
        let k = pc(pen) as u8; inc[u] += k; inc[w] += k;
        for x in Bits(pen) {
            inc[x] += 1;
            for a in Bits(st.adj[x] & (st.adj[u] | st.adj[w])) { inc[a] += 1; }
        }
        for v in Bits(pen | b1u | b1w) { if st.p[v] + inc[v] > cfg.pm { return false; } }
    }
    if cfg.wm == 2 || cfg.wm == 3 {
        let m = if cfg.wm == 2 { &st.m2 } else { &st.m3 };
        if (n2u & m[w]) | (n2w & m[u]) != 0 { return false; }
        if (b2w & m[u]) | (b2u & m[w]) != 0 { return false; }
        for x in Bits(st.adj[u]) { if b1w & m[x] != 0 { return false; } }
        for x in Bits(st.adj[w]) { if b1u & m[x] != 0 { return false; } }
    }
    true
}
#[inline(always)]
fn upd(st: &mut St, x: usize, s: u64) {
    let h = st.reach[x] & s;
    if h != 0 { st.r[x] += pc(h) as u8; st.m3[x] |= st.m2[x] & s; st.m2[x] |= h; }
    st.reach[x] |= s;
}
fn fast_add(cfg: &Cfg, st: &mut St, u: usize, w: usize) {
    let (au, aw, n2u, n2w) = (st.adj[u], st.adj[w], st.n2[u], st.n2[w]);
    let b1u = au | bit(u); let b1w = aw | bit(w);
    let pen = n2u & n2w;
    if pen != 0 {
        let k = pc(pen) as u8; st.p[u] += k; st.p[w] += k;
        for x in Bits(pen) { st.p[x] += 1; for a in Bits(st.adj[x] & (au | aw)) { st.p[a] += 1; } }
    }
    upd(st, u, b1w | n2w); upd(st, w, b1u | n2u);
    for x in Bits(au) { upd(st, x, b1w); st.n2[x] |= bit(w); }
    for x in Bits(aw) { upd(st, x, b1u); st.n2[x] |= bit(u); }
    for x in Bits(n2u) { upd(st, x, bit(w)); }
    for x in Bits(n2w) { upd(st, x, bit(u)); }
    st.n2[u] |= aw; st.n2[w] |= au;
    link(cfg, st, u, w);
}
#[inline]
fn link(cfg: &Cfg, st: &mut St, u: usize, w: usize) {
    st.adj[u] |= bit(w); st.adj[w] |= bit(u);
    st.cand[u] &= !bit(w); st.cand[w] &= !bit(u);
    for &x in &[u, w] {
        st.deg[x] += 1;
        if st.deg[x] as usize == cfg.d {
            st.sat |= bit(x);
            for y in Bits(st.cand[x]) { st.cand[y] &= !bit(x); }
            st.cand[x] = 0;
        }
    }
}
// add with validity check; false = impossible
fn add(cfg: &Cfg, st: &mut St, g: &mut Gen, u: usize, w: usize) -> bool {
    if st.adj[u] & bit(w) != 0 { return true; }
    if (st.sat >> u | st.sat >> w) & 1 != 0 { return false; }
    if cfg.kind == Kind::Pent {
        let mk = masks(cfg, st);
        if !fast_check(cfg, st, &mk, u, w) { return false; }
        fast_add(cfg, st, u, w);
        true
    } else {
        if cfg.kind == Kind::Quad && st.adj[u] & st.adj[w] != 0 { return false; }
        link(cfg, st, u, w);
        gen_recompute(cfg, st, g)
    }
}
fn blank(cfg: &Cfg) -> St {
    let mut st = St { adj: [0; N], cand: [0; N], n2: [0; N], reach: [0; N], m2: [0; N], m3: [0; N], r: [0; N], deg: [0; N], p: [0; N], sat: 0 };
    for v in 0..cfg.n { st.cand[v] = cfg.all & !bit(v); st.reach[v] = bit(v); }
    st
}
fn from_adj(cfg: &Cfg, adj: &[u64; N], g: &mut Gen) -> Option<St> {
    let mut st = blank(cfg);
    if cfg.kind == Kind::Pent {
        for u in 0..cfg.n { for w in Bits(adj[u] & !(bit(u) | (bit(u) - 1))) { if !add(cfg, &mut st, g, u, w) { return None; } } }
    } else {
        for u in 0..cfg.n { for w in Bits(adj[u] & !(bit(u) | (bit(u) - 1))) { link(cfg, &mut st, u, w); } }
        if !gen_recompute(cfg, &mut st, g) { return None; }
        if cfg.kind == Kind::Quad { for u in 0..cfg.n { for w in Bits(st.adj[u]) { if st.adj[u] & st.adj[w] != 0 { return None; } } } }
    }
    Some(st)
}

#[derive(Clone)]
struct Clause { e: [(u8, u8); 64], len: usize }
enum Res { Fail, Solved, Branch(Clause) }

#[inline]
fn compat(cfg: &Cfg, st: &St, s: usize) -> u64 {
    if cfg.kind != Kind::Pent { !bit(s) }
    else if cfg.pm == 0 { !st.reach[s] }
    else { !(st.adj[s] | st.n2[s] | bit(s)) }
}
#[inline]
fn drop_c(st: &mut St, u: usize, w: usize) { st.cand[u] &= !bit(w); st.cand[w] &= !bit(u); }

// Root condition once the ball of vertex 0 is final
fn root_ok(cfg: &Cfg, st: &St) -> bool {
    if cfg.kind != Kind::Pent || !cfg.root { return true; }
    if st.p[0] != cfg.pm { return false; }
    match cfg.wm {
        2 => st.m2[0] != 0,
        3 => st.m3[0] != 0,
        x if x >= 4 => Bits(st.m3[0]).any(|y| pc(st.adj[y] & st.n2[0]) == cfg.wm as u32),
        _ => true,
    }
}

fn propagate(cfg: &Cfg, st: &mut St, g: &mut Gen) -> Res {
    let n = cfg.n; let d = cfg.d;
    let mut dirty = true; // edges were added since the last validity filter
    'outer: loop {
        if dirty {
            if cfg.kind == Kind::Pent {
                let mk = masks(cfg, st);
                for u in Bits(cfg.all & !st.sat) {
                    for w in Bits(st.cand[u] & !(bit(u) | (bit(u) - 1))) {
                        if !fast_check(cfg, st, &mk, u, w) { drop_c(st, u, w); }
                    }
                }
            } else {
                if !gen_recompute(cfg, st, g) { return Res::Fail; }
                for u in Bits(cfg.all & !st.sat) {
                    for w in Bits(st.cand[u] & !(bit(u) | (bit(u) - 1))) {
                        if !gen_check(cfg, st, g, u, w) { drop_c(st, u, w); }
                    }
                }
            }
            dirty = false;
        }
        // degree feasibility
        for u in Bits(cfg.all & !st.sat) {
            let k = d as u32 - st.deg[u] as u32; let c = pc(st.cand[u]);
            if c < k { return Res::Fail; }
            if c == k {
                for w in Bits(st.cand[u]) { if !add(cfg, st, g, u, w) { return Res::Fail; } }
                dirty = true; continue 'outer;
            }
        }
        // final vertices: saturated with all neighbours saturated -> their 2-ball is final
        let mut fin = 0u64;
        for u in Bits(st.sat) { if st.adj[u] & !st.sat == 0 { fin |= bit(u); } }
        // level-2 edges and shared children of the root are final only when all of its 2-ball is saturated
        if fin & 1 != 0 && st.n2[0] & !st.sat == 0 && !root_ok(cfg, st) { return Res::Fail; }
        // pairs of saturated vertices
        let mut best_len = usize::MAX; let mut best = (0u8, 0usize, 0usize); // kind,u,w
        for u in Bits(st.sat) {
            for w in Bits(st.sat & !st.reach[u] & !(bit(u) | (bit(u) - 1))) {
                if (fin >> u | fin >> w) & 1 != 0 { return Res::Fail; }
                let mut c = 0;
                for a in Bits(st.adj[u] & !st.sat) { c += pc(st.cand[a] & st.adj[w]); }
                if c == 0 { return Res::Fail; }
                if c == 1 {
                    for a in Bits(st.adj[u] & !st.sat) {
                        let t = st.cand[a] & st.adj[w];
                        if t != 0 { if !add(cfg, st, g, a, t.trailing_zeros() as usize) { return Res::Fail; } }
                        if t != 0 { break; }
                    }
                    dirty = true; continue 'outer;
                }
                if (c as usize) < best_len { best_len = c as usize; best = (2, u, w); }
            }
        }
        // unsaturated vertices against final vertices: hitting sets
        let mut removed = false;
        for w in Bits(cfg.all & !st.sat) {
            let k = d - st.deg[w] as usize;
            let c = st.cand[w];
            let mut ts = [0u64; N]; let mut nt = 0;
            for u in Bits(fin & !st.reach[w]) {
                let t = c & st.n2[u];
                if t == 0 { return Res::Fail; }
                let l = pc(t) as usize;
                if l == 1 {
                    if !add(cfg, st, g, w, t.trailing_zeros() as usize) { return Res::Fail; }
                    dirty = true; continue 'outer;
                }
                if l < best_len { best_len = l; best = (1, u, w); }
                ts[nt] = t; nt += 1;
            }
            let l = pc(c) as usize - k + 1;
            if l < best_len { best_len = l; best = (0, w, w); }
            if k <= 3 {
                let mut keep = 0u64;
                for s in Bits(c) {
                    let ok = match k {
                        1 => ts[..nt].iter().all(|t| t >> s & 1 == 1),
                        2 => {
                            let mut i = c & compat(cfg, st, s);
                            for &t in &ts[..nt] { if t >> s & 1 == 0 { i &= t; } }
                            i != 0
                        }
                        _ => {
                            let c1 = c & compat(cfg, st, s);
                            let mut t0 = c1;
                            for &t in &ts[..nt] { if t >> s & 1 == 0 && pc(t & c1) < pc(t0) { t0 = t & c1; } }
                            Bits(t0).any(|s2| {
                                let mut i = c1 & compat(cfg, st, s2);
                                for &t in &ts[..nt] { if (t >> s | t >> s2) & 1 == 0 { i &= t; } }
                                i != 0
                            })
                        }
                    };
                    if ok { keep |= bit(s); }
                }
                if keep != c {
                    if (pc(keep) as usize) < k { return Res::Fail; }
                    for s in Bits(c & !keep) { drop_c(st, w, s); }
                    removed = true;
                }
            }
        }
        if removed { continue 'outer; }
        if st.sat == cfg.all {
            for v in 0..n { if st.reach[v] != cfg.all { return Res::Fail; } }
            return Res::Solved;
        }
        let mut cl = Clause { e: [(0, 0); 64], len: 0 };
        match best.0 {
            2 => for a in Bits(st.adj[best.1] & !st.sat) { for b in Bits(st.cand[a] & st.adj[best.2]) { cl.e[cl.len] = (a as u8, b as u8); cl.len += 1; } },
            1 => for s in Bits(st.cand[best.2] & st.n2[best.1]) { cl.e[cl.len] = (best.2 as u8, s as u8); cl.len += 1; },
            _ => for s in Bits(st.cand[best.1]) { if cl.len < best_len { cl.e[cl.len] = (best.1 as u8, s as u8); cl.len += 1; } },
        }
        return Res::Branch(cl);
    }
}

// ---------- isomorphism (merge only on an explicit verified relabelling) ----------
#[inline(always)]
fn mix(mut x: u64) -> u64 { x ^= x >> 30; x = x.wrapping_mul(0xbf58476d1ce4e5b9); x ^= x >> 27; x = x.wrapping_mul(0x94d049bb133111eb); x ^ (x >> 31) }
fn distinct(c: &[u64]) -> usize { let mut v = [0u64; N]; let n = c.len(); v[..n].copy_from_slice(c); v[..n].sort_unstable(); let mut k = 1; for i in 1..n { if v[i] != v[i - 1] { k += 1; } } k }
fn refine(n: usize, adj: &[u64; N], c: &mut [u64; N]) -> u64 {
    let mut cnt = distinct(&c[..n]);
    loop {
        let mut d = [0u64; N];
        for v in 0..n { let mut s = 0u64; for y in Bits(adj[v]) { s = s.wrapping_add(mix(c[y] ^ 0x9e3779b97f4a7c15)); } d[v] = mix(c[v].wrapping_mul(3).wrapping_add(mix(s))); }
        *c = d;
        let k = distinct(&c[..n]);
        if k == cnt { break; }
        cnt = k;
    }
    let mut h = cnt as u64;
    for v in 0..n { h = h.wrapping_add(mix(c[v] ^ 0x5555)); }
    mix(h)
}
fn colour0(n: usize, adj: &[u64; N]) -> ([u64; N], u64) {
    let mut c = [0u64; N];
    for v in 0..n { c[v] = 1 + pc(adj[v]) as u64; }
    let h = refine(n, adj, &mut c);
    (c, h)
}
// returns Some(true/false) or None when the budget ran out
fn iso(n: usize, a: &[u64; N], ca: &[u64; N], b: &[u64; N], cb: &[u64; N], budget: &mut i64) -> Option<bool> {
    let mut va: Vec<(u64, usize)> = (0..n).map(|v| (ca[v], v)).collect(); va.sort_unstable();
    let mut vb: Vec<(u64, usize)> = (0..n).map(|v| (cb[v], v)).collect(); vb.sort_unstable();
    for i in 0..n { if va[i].0 != vb[i].0 { return Some(false); } }
    // smallest non-singleton class
    let mut bs = (usize::MAX, 0, 0); let mut i = 0;
    while i < n { let mut j = i; while j < n && va[j].0 == va[i].0 { j += 1; } if j - i > 1 && j - i < bs.0 { bs = (j - i, i, j); } i = j; }
    if bs.0 == usize::MAX {
        let mut m = [0usize; N];
        for i in 0..n { m[va[i].1] = vb[i].1; }
        for v in 0..n { let mut s = 0u64; for y in Bits(a[v]) { s |= bit(m[y]); } if s != b[m[v]] { return Some(false); } }
        return Some(true);
    }
    let mut c1 = *ca; let x = va[bs.1].1; c1[x] = mix(c1[x] ^ 0xabcdef); let h1 = refine(n, a, &mut c1);
    for i in bs.1..bs.2 {
        *budget -= 1; if *budget < 0 { return None; }
        let mut c2 = *cb; let y = vb[i].1; c2[y] = mix(c2[y] ^ 0xabcdef); let h2 = refine(n, b, &mut c2);
        if h1 != h2 { continue; }
        match iso(n, a, &c1, b, &c2, budget) { Some(false) => {} o => return o }
    }
    Some(false)
}
#[derive(Default)]
struct Pool { g: Vec<[u64; N]>, h: HashMap<u64, Vec<u32>>, unsure: u64 }
impl Pool {
    fn insert(&mut self, n: usize, adj: &[u64; N], budget: i64) -> bool {
        let (c, h) = colour0(n, adj);
        let b = self.h.entry(h).or_default();
        for &i in b.iter() {
            let a2 = &self.g[i as usize];
            let (c2, _) = colour0(n, a2);
            let mut bu = budget;
            match iso(n, adj, &c, a2, &c2, &mut bu) { Some(true) => return false, None => self.unsure += 1, _ => {} }
        }
        b.push(self.g.len() as u32);
        self.g.push(*adj);
        true
    }
}

// plain BFS check, independent of all incremental data
fn bfs_diam_ok(n: usize, d: usize, adj: &[u64; N]) -> bool {
    for s in 0..n {
        if pc(adj[s]) as usize != d || adj[s] >> s & 1 == 1 { return false; }
        for y in Bits(adj[s]) { if adj[y] >> s & 1 == 0 { return false; } }
        let mut dist = vec![99usize; n]; dist[s] = 0; let mut q = vec![s]; let mut i = 0;
        while i < q.len() { let x = q[i]; i += 1; for y in 0..n { if adj[x] >> y & 1 == 1 && dist[y] == 99 { dist[y] = dist[x] + 1; q.push(y); } } }
        if dist.iter().any(|&x| x > 3) { return false; }
    }
    true
}

fn start_graph(cfg: &Cfg) -> [u64; N] {
    let mut a = [0u64; N];
    let mut e = |x: usize, y: usize| { a[x] |= bit(y); a[y] |= bit(x); };
    match cfg.kind {
        Kind::Tri => { e(0, 1); e(1, 2); e(0, 2); }
        Kind::Quad => { e(0, 1); e(1, 2); e(2, 3); e(0, 3); }
        Kind::Pent | Kind::Any => for i in 1..=cfg.d { e(0, i); },
    }
    a
}

// next vertex to saturate while completing the ball of vertex 0 (None when its 2-ball is saturated)
fn ball_vertex(st: &St) -> Option<usize> {
    if st.sat & 1 == 0 { return Some(0); }
    for a in Bits(st.adj[0]) { if st.sat >> a & 1 == 0 { return Some(a); } }
    for a in Bits(st.adj[0]) { for b in Bits(st.adj[a]) { if st.sat >> b & 1 == 0 { return Some(b); } } }
    None
}

struct Frontier { states: Vec<[u64; N]>, solutions: Vec<[u64; N]>, expanded: u64, merged: u64, unsure: u64, balls: usize }

fn build_frontier(cfg: &Cfg, target: usize, verbose: bool) -> Frontier {
    let mut g = Gen::new();
    let mut pools: BTreeMap<usize, Pool> = BTreeMap::new();
    let mut done: BTreeMap<usize, Pool> = BTreeMap::new(); // root ball complete
    let mut sols = vec![]; let (mut expd, mut merged, mut unsure) = (0u64, 0u64, 0u64);
    let a0 = start_graph(cfg);
    let ec = |a: &[u64; N]| -> usize { a.iter().map(|x| pc(*x) as usize).sum::<usize>() / 2 };
    pools.entry(ec(&a0)).or_default().insert(cfg.n, &a0, 1000);
    let mut balls = 0;
    for phase in 0..2 {
        if phase == 1 { balls = done.values().map(|p| p.g.len()).sum(); pools = std::mem::take(&mut done); }
        loop {
            let total: usize = pools.values().map(|p| p.g.len()).sum();
            if phase == 1 && total >= target { break; }
            let (m, pool) = match pools.pop_first() { Some(x) => x, None => break };
            unsure += pool.unsure;
            if verbose && phase == 1 { println!("  frontier level edges={} states={} total={}", m, pool.g.len(), total); }
            for a in pool.g.iter() {
                expd += 1;
                let mut st = match from_adj(cfg, a, &mut g) { Some(s) => s, None => continue };
                let cl = match propagate(cfg, &mut st, &mut g) { Res::Fail => continue, Res::Solved => { sols.push(st.adj); continue; } Res::Branch(c) => c };
                let mut opts: Vec<(usize, usize)> = vec![];
                if phase == 0 {
                    match ball_vertex(&st) {
                        None => { if !done.entry(ec(&st.adj)).or_default().insert(cfg.n, &st.adj, 3000) { merged += 1; } continue; }
                        Some(v) => {
                            // every completion joins v to at least one of these; untouched vertices are interchangeable
                            let mut iso_used = false;
                            for s in Bits(st.cand[v]) { if st.deg[s] == 0 { if iso_used { continue; } iso_used = true; } opts.push((v, s)); }
                        }
                    }
                } else { for i in 0..cl.len { opts.push((cl.e[i].0 as usize, cl.e[i].1 as usize)); } }
                for (u, w) in opts {
                    let mut s2 = st.clone();
                    if !add(cfg, &mut s2, &mut g, u, w) { continue; }
                    match propagate(cfg, &mut s2, &mut g) {
                        Res::Fail => {}
                        Res::Solved => sols.push(s2.adj),
                        Res::Branch(_) => {
                            let e = ec(&s2.adj);
                            debug_assert!(e > m);
                            if !pools.entry(e).or_default().insert(cfg.n, &s2.adj, 3000) { merged += 1; }
                        }
                    }
                }
            }
        }
    }
    let mut states = vec![];
    for (_, p) in pools { unsure += p.unsure; states.extend(p.g); }
    Frontier { states, solutions: sols, expanded: expd, merged, unsure, balls }
}

struct Ctx { g: Gen, nodes: u64, calls: u64, sols: Vec<[u64; N]>, limit: u64 }
fn dfs(cfg: &Cfg, st: &St, cl: &Clause, cx: &mut Ctx) {
    cx.nodes += 1;
    if cx.nodes > cx.limit { return; }
    let mut base = st.clone();
    for i in 0..cl.len {
        let (u, w) = (cl.e[i].0 as usize, cl.e[i].1 as usize);
        let mut s = base.clone();
        cx.calls += 1;
        if add(cfg, &mut s, &mut cx.g, u, w) {
            match propagate(cfg, &mut s, &mut cx.g) {
                Res::Fail => {}
                Res::Solved => cx.sols.push(s.adj),
                Res::Branch(c) => dfs(cfg, &s, &c, cx),
            }
        }
        drop_c(&mut base, u, w); // later branches: this edge is absent
    }
}
fn run_state(cfg: &Cfg, a: &[u64; N], cx: &mut Ctx) {
    if let Some(mut st) = from_adj(cfg, a, &mut cx.g) {
        match propagate(cfg, &mut st, &mut cx.g) {
            Res::Fail => {}
            Res::Solved => cx.sols.push(st.adj),
            Res::Branch(c) => dfs(cfg, &st, &c, cx),
        }
    }
}

struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); mix(self.0) } fn below(&mut self, n: usize) -> usize { (self.next() % n as u64) as usize } }

fn shuffle<T>(v: &mut [T], r: &mut Rng) { for i in (1..v.len()).rev() { let j = r.below(i + 1); v.swap(i, j); } }

fn run_class(cfg: &Cfg, threads: usize, target: usize, sample: usize, limit: u64, verbose: bool) -> (Vec<[u64; N]>, u64, bool) {
    let t0 = Instant::now();
    let mut f = build_frontier(cfg, target, verbose);
    println!("class {} n={} d={}: balls={} frontier={} expanded={} merged={} unsure={} direct_solutions={} t={:.1}s", cname(cfg), cfg.n, cfg.d, f.balls, f.states.len(), f.expanded, f.merged, f.unsure, f.solutions.len(), t0.elapsed().as_secs_f64());
    let total = f.states.len();
    let mut rng = Rng(12345);
    shuffle(&mut f.states, &mut rng); // makes progress readable as a random sample
    let work = if sample > 0 && sample < total { sample } else { total };
    let next = AtomicUsize::new(0); let donec = AtomicUsize::new(0); let nodes = AtomicU64::new(0); let calls = AtomicU64::new(0); let capped = AtomicU64::new(0);
    let sols: Mutex<Vec<[u64; N]>> = Mutex::new(f.solutions.clone());
    let last = Mutex::new((Instant::now(), 0u64, 0f64)); // last print, max nodes of a state, sum of squares
    let t1 = Instant::now();
    std::thread::scope(|sc| {
        for _ in 0..threads { sc.spawn(|| {
            let mut cx = Ctx { g: Gen::new(), nodes: 0, calls: 0, sols: vec![], limit };
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                if i >= work { break; }
                cx.nodes = 0; cx.calls = 0; cx.sols.clear();
                run_state(cfg, &f.states[i], &mut cx);
                if cx.nodes > limit { capped.fetch_add(1, Ordering::Relaxed); }
                if !cx.sols.is_empty() { let mut s = sols.lock().unwrap(); for x in &cx.sols { if s.len() < 20 && cfg.n >= 40 { println!("SOLUTION {:?}", &x[..cfg.n]); } s.push(*x); } }
                let nn = nodes.fetch_add(cx.nodes, Ordering::Relaxed) + cx.nodes; calls.fetch_add(cx.calls, Ordering::Relaxed);
                let dn = donec.fetch_add(1, Ordering::Relaxed) + 1;
                let mut l = last.lock().unwrap();
                l.1 = l.1.max(cx.nodes); l.2 += (cx.nodes as f64) * (cx.nodes as f64);
                if l.0.elapsed().as_secs_f64() > 20.0 {
                    l.0 = Instant::now(); let el = t1.elapsed().as_secs_f64();
                    let mean = nn as f64 / dn as f64; let sd = ((l.2 / dn as f64 - mean * mean).max(0.0) / dn as f64).sqrt();
                    println!("  [{}] {}/{} states, nodes={} (mean/state {:.0}+-{:.0}, max {}), {:.0}s, {:.0} nodes/s, projected total {:.0}s at {} threads, sols={}", cname(cfg), dn, total, nn, mean, sd, l.1, el, nn as f64 / el, el * total as f64 / dn as f64, threads, sols.lock().unwrap().len());
                    std::io::stdout().flush().ok();
                }
            }
        }); }
    });
    let el = t1.elapsed().as_secs_f64(); let nn = nodes.load(Ordering::Relaxed);
    let complete = work == total && capped.load(Ordering::Relaxed) == 0;
    println!("class {} {}: states {}/{} nodes={} calls={} max/state={} capped={} raw_sols={} dfs_time={:.1}s ({:.0} nodes/s) projected_full={:.0}s", cname(cfg), if complete { "COMPLETE" } else { "SAMPLE ONLY" }, work, total, nn, calls.load(Ordering::Relaxed), last.lock().unwrap().1, capped.load(Ordering::Relaxed), sols.lock().unwrap().len(), el, nn as f64 / el.max(1e-9), el * total as f64 / work.max(1) as f64);
    std::io::stdout().flush().ok();
    let s = sols.into_inner().unwrap();
    (s, nn + f.expanded, complete)
}

fn cmd_run(a: &[String]) {
    // run n d threads target [sample] [limit] [class]
    let n: usize = a[0].parse().unwrap(); let d: usize = a[1].parse().unwrap(); let th: usize = a[2].parse().unwrap(); let tg: usize = a[3].parse().unwrap();
    let sample: usize = a.get(4).map_or(0, |x| x.parse().unwrap()); let limit: u64 = a.get(5).map_or(u64::MAX, |x| { let v: u64 = x.parse().unwrap(); if v == 0 { u64::MAX } else { v } });
    let only = a.get(6).cloned();
    let t0 = Instant::now(); let mut tot = 0; let mut nodes = 0; let mut allc = true;
    let list = match only.as_deref() { Some("any") => vec![class_any(n, d)], Some("pany") => vec![class_pany(n, d)], _ => classes(n, d) };
    for cfg in list {
        if let Some(o) = &only { if *o != cname(&cfg) { continue; } }
        let (s, nn, c) = run_class(&cfg, th, tg, sample, limit, n >= 40);
        nodes += nn; allc &= c;
        let mut p = Pool::default(); let mut bad = 0;
        for x in &s { if !bfs_diam_ok(n, d, x) { bad += 1; } p.insert(n, x, i64::MAX); }
        println!("class {} n={} d={}: noniso solutions = {} (bfs failures {})", cname(&cfg), n, d, p.g.len(), bad);
        tot += p.g.len();
    }
    println!("RESULT n={} d={} noniso={} nodes={} all_states_done={} classes={} time={:.1}s", n, d, tot, nodes, allc, only.unwrap_or("all".into()), t0.elapsed().as_secs_f64());
}

// ---------- planted-solution tests ----------
struct Info { kind: Kind, p: Vec<usize>, w: Vec<usize>, tri: Option<[usize; 3]>, quad: Option<[usize; 4]> }
// everything here is computed by naive path enumeration, not by engine code
fn info(n: usize, a: &[u64; N]) -> Info {
    let nb: Vec<Vec<usize>> = (0..n).map(|v| (0..n).filter(|&y| a[v] >> y & 1 == 1).collect()).collect();
    let e = |x: usize, y: usize| a[x] >> y & 1 == 1;
    let (mut tri, mut quad) = (None, None);
    let mut p = vec![0; n]; let mut w = vec![0; n];
    for v in 0..n {
        let mut c = vec![0; n]; c[v] = 1;
        for &x in &nb[v] { c[x] += 1; for &y in &nb[x] { if y == v { continue; } c[y] += 1; if e(y, v) { tri = Some([v, x, y]); }
            for &z in &nb[y] { if z == x { continue; } c[z] += 1; if z != v && e(z, v) { quad = Some([v, x, y, z]); }
                for &t in &nb[z] { if t != y && t != x && t != v && z != v && e(t, v) { p[v] += 1; } } } } }
        p[v] /= 2; w[v] = *c.iter().max().unwrap();
    }
    let kind = if tri.is_some() { Kind::Tri } else if quad.is_some() { Kind::Quad } else { Kind::Pent };
    Info { kind, p, w, tri, quad }
}
fn anneal(n: usize, d: usize, girth5: bool, r: &mut Rng, iters: usize) -> Option<[u64; N]> {
    let mut a = [0u64; N];
    for i in 0..n { for k in 1..=d / 2 { let j = (i + k) % n; a[i] |= bit(j); a[j] |= bit(i); } if d % 2 == 1 { let j = (i + n / 2) % n; a[i] |= bit(j); a[j] |= bit(i); } }
    let cost = |a: &[u64; N]| -> i32 {
        let mut c = 0;
        for v in 0..n {
            let mut b1 = bit(v) | a[v]; for x in Bits(a[v]) { b1 |= a[x]; }
            if girth5 { c += 3 * ((1 + d * d) as i32 - pc(b1) as i32); }
            let mut b2 = b1; for x in Bits(b1) { b2 |= a[x]; }
            c += n as i32 - pc(b2) as i32;
        }
        c
    };
    let mut ed: Vec<(usize, usize)> = vec![]; for i in 0..n { for j in Bits(a[i]) { if j < i { ed.push((i, j)); } } }
    let mut cur = i32::MAX / 2;
    for it in 0..iters {
        let t = 2.5 * (1.0 - it as f64 / iters as f64) + 0.15;
        let i = r.below(ed.len()); let j = r.below(ed.len()); if i == j { continue; }
        let (x, y) = ed[i]; let (mut u, mut v) = ed[j]; if r.below(2) == 0 { std::mem::swap(&mut u, &mut v); }
        if x == u || x == v || y == u || y == v || a[x] >> u & 1 == 1 || a[y] >> v & 1 == 1 { continue; }
        let old = a;
        a[x] ^= bit(y) | bit(u); a[y] ^= bit(x) | bit(v); a[u] ^= bit(v) | bit(x); a[v] ^= bit(u) | bit(y);
        let c = cost(&a);
        let warm = it < 40 * ed.len();
        if warm || c <= cur || (r.next() >> 11) as f64 / ((1u64 << 53) as f64) < (-((c - cur) as f64) / t).exp() { cur = c; ed[i] = (x, u); ed[j] = (y, v); if c == 0 && !warm { return Some(a); } } else { a = old; }
    }
    None
}
#[derive(Default)]
struct PlantStat { checks: u64, descents: u64, xchecks: u64, by: BTreeMap<String, u64> }
// full comparison of the incremental bitset data and the fast edge test with naive recounting
fn cross(cfg: &Cfg, st: &St, g: &mut Gen, ps: &mut PlantStat) {
    let mut s2 = st.clone(); let ok = gen_recompute(cfg, &mut s2, g); assert!(ok);
    let inf = info(cfg.n, &st.adj);
    for v in 0..cfg.n {
        assert_eq!(s2.r[v], st.r[v]); assert_eq!(s2.reach[v], st.reach[v]); assert_eq!(s2.n2[v], st.n2[v]); assert_eq!(inf.p[v], st.p[v] as usize);
        for u in 0..cfg.n { if u != v { let w = g.w[v][u]; assert_eq!(w >= 2, st.m2[v] >> u & 1 == 1); assert_eq!(w >= 3, st.m3[v] >> u & 1 == 1); } }
    }
    let free = Cfg { pm: 250, wm: 0, ..*cfg }; let mk = masks(cfg, st);
    for u in 0..cfg.n { for w in 0..u { if (st.sat >> u | st.sat >> w | st.adj[u] >> w) & 1 == 0 {
        let base = fast_check(&free, st, &mk, u, w);
        assert_eq!(base, gen_check(cfg, st, g, u, w));
        if base {
            let mut b = st.adj; b[u] |= bit(w); b[w] |= bit(u); let i2 = info(cfg.n, &b);
            let want = i2.p.iter().all(|&x| x <= cfg.pm as usize) && (cfg.wm == 0 || i2.w.iter().all(|&x| x <= cfg.wm as usize));
            assert_eq!(want, fast_check(cfg, st, &mk, u, w));
        }
        ps.xchecks += 1;
    } } }
}
fn check_state(cfg: &Cfg, st: &mut St, t: &[u64; N], g: &mut Gen, ps: &mut PlantStat, what: &str) -> Option<Clause> {
    ps.checks += 1; *ps.by.entry(format!("d{}n{} {}", cfg.d, cfg.n, cname(cfg))).or_default() += 1;
    let before = st.clone();
    let res = propagate(cfg, st, g);
    let bad = |m: &str| -> ! { panic!("PLANT FAILURE {} {} cfg={:?}\n truth={:?}\n partial={:?}", what, m, cfg, &t[..cfg.n], &before.adj[..cfg.n]) };
    for v in 0..cfg.n { if st.adj[v] & !t[v] != 0 { bad("forced a false edge"); } }
    match res {
        Res::Fail => bad("rejected a completable state"),
        Res::Solved => { if st.adj[..cfg.n] != t[..cfg.n] { bad("wrong solution"); } None }
        Res::Branch(c) => {
            for v in 0..cfg.n { if t[v] & !st.adj[v] & !st.cand[v] != 0 { bad("removed a true candidate"); } }
            if !(0..c.len).any(|i| t[c.e[i].0 as usize] >> c.e[i].1 & 1 == 1) { bad("clause misses the solution"); }
            Some(c)
        }
    }
}
fn plant_graph(n: usize, d: usize, a: &[u64; N], r: &mut Rng, g: &mut Gen, ps: &mut PlantStat, reps: usize) {
    let inf = info(n, a); let rm = (moore(d) - n) as u32; let all = bit(n) - 1;
    let pmax = *inf.p.iter().max().unwrap(); let wmax = *inf.w.iter().max().unwrap();
    let c0 = Cfg { n, d, rmax: rm, kind: inf.kind, pm: 0, wm: 0, root: true, all };
    // the class this graph belongs to, plus the two catch-all classes
    let mut list = vec![class_any(n, d)];
    if inf.kind == Kind::Pent { list.push(Cfg { pm: pmax as u8, wm: if pmax > 0 { 0 } else { wmax as u8 }, ..c0 }); list.push(class_pany(n, d)); } else { list.push(c0); }
    for cfg in &list {
        if cfg.root { assert!(classes(n, d).iter().any(|c| cname(c) == cname(cfg)), "class {} missing from the list", cname(cfg)); }
        for _ in 0..reps {
            // relabel so that the start graph and an admissible root sit on the engine's labels
            let mut head: Vec<usize> = match cfg.kind { Kind::Tri => inf.tri.unwrap().to_vec(), Kind::Quad => inf.quad.unwrap().to_vec(), _ => {
                let rs: Vec<usize> = (0..n).filter(|&v| !cfg.root || (inf.p[v] == pmax && (pmax > 0 || inf.w[v] == wmax))).collect();
                let v = rs[r.below(rs.len())]; let mut h = vec![v]; h.extend(Bits(a[v])); h } };
            let mut rest: Vec<usize> = (0..n).filter(|v| !head.contains(v)).collect(); shuffle(&mut rest, r); head.extend(rest);
            let mut pos = [0usize; N]; for (i, &v) in head.iter().enumerate() { pos[v] = i; }
            let mut t = [0u64; N]; for v in 0..n { for y in Bits(a[v]) { t[pos[v]] |= bit(pos[y]); } }
            let sg = start_graph(cfg); for v in 0..n { assert!(sg[v] & !t[v] == 0); }
            // reveal a random part, sometimes structured as the complete ball of vertex 0
            let mut part = sg; let mode = r.below(4);
            if mode == 1 { let b = bit(0) | t[0] | Bits(t[0]).fold(0, |s, x| s | t[x]); for x in Bits(b) { part[x] |= t[x]; for y in Bits(t[x]) { part[y] |= bit(x); } } }
            let dens = if mode == 0 { 0 } else { r.below(90) };
            for u in 0..n { for w in Bits(t[u]) { if w < u && r.below(100) < dens { part[u] |= bit(w); part[w] |= bit(u); } } }
            let mut st = from_adj(cfg, &part, g).unwrap_or_else(|| panic!("PLANT FAILURE from_adj rejected {:?}", part));
            // sometimes also forbid random non-edges, as exclusion branching does
            if r.below(2) == 0 { for _ in 0..r.below(60) { let (u, w) = (r.below(n), r.below(n)); if u != w && t[u] >> w & 1 == 0 { drop_c(&mut st, u, w); } } }
            ps.descents += 1;
            let exclude = r.below(2) == 0;
            let mut cl = check_state(cfg, &mut st, &t, g, ps, "start");
            while let Some(c) = cl {
                if cfg.kind == Kind::Pent && r.below(12) == 0 { cross(cfg, &st, g, ps); }
                let good: Vec<usize> = (0..c.len).filter(|&i| t[c.e[i].0 as usize] >> c.e[i].1 & 1 == 1).collect();
                let i = if exclude { good[0] } else { good[r.below(good.len())] };
                if exclude { for j in 0..i { drop_c(&mut st, c.e[j].0 as usize, c.e[j].1 as usize); } }
                if !add(cfg, &mut st, g, c.e[i].0 as usize, c.e[i].1 as usize) { panic!("PLANT FAILURE add rejected a true edge"); }
                cl = check_state(cfg, &mut st, &t, g, ps, "descent");
            }
        }
    }
}
fn cmd_plant(a: &[String]) {
    // plant seconds seed
    let secs: f64 = a[0].parse().unwrap(); let mut r = Rng(a[1].parse().unwrap()); let mut g = Gen::new(); let mut ps = PlantStat::default();
    let plan: Vec<(usize, usize, bool)> = vec![(3, 10, false), (3, 12, false), (3, 14, false), (3, 16, false), (3, 18, false), (3, 20, false), (3, 12, true), (3, 14, true), (3, 16, true), (3, 18, true), (3, 20, true),
        (4, 15, false), (4, 20, false), (4, 25, false), (4, 28, false), (4, 30, false), (4, 32, false), (4, 34, false), (4, 35, false), (4, 36, false), (4, 22, true), (4, 25, true), (4, 28, true), (4, 30, true), (4, 32, true), (4, 34, true), (4, 35, true), (4, 36, true)];
    let t0 = Instant::now(); let mut found: BTreeMap<(usize, usize, bool), (u64, u64)> = BTreeMap::new();
    while t0.elapsed().as_secs_f64() < secs { for &(d, n, g5) in &plan {
        let e = found.entry((d, n, g5)).or_default(); e.0 += 1;
        if let Some(x) = anneal(n, d, g5, &mut r, if d == 3 { 60000 } else { 250000 }) { assert!(bfs_diam_ok(n, d, &x)); e.1 += 1; plant_graph(n, d, &x, &mut r, &mut g, &mut ps, 6); }
    } }
    for (k, v) in &found { println!("graphs d={} n={} girth5_target={}: found {} of {} anneals", k.0, k.1, k.2, v.1, v.0); }
    for (k, v) in &ps.by { println!("  checks {}: {}", k, v); }
    // incremental data against naive recounting on random partial graphs in the tight regime (no planted graph needed)
    let x0 = ps.xchecks; let mut runs = 0u64; let t1 = Instant::now(); let (mut sum, mut mx) = (0usize, 0usize);
    while t1.elapsed().as_secs_f64() < secs / 4.0 { for &(d, n) in &[(4usize, 48usize), (4, 49), (4, 50), (4, 48), (3, 18), (4, 40)] { for cfg in classes(n, d) { if cfg.kind != Kind::Pent { continue; }
        let mut st = blank(&cfg); let mut cs: Vec<(usize, usize)> = (0..n).flat_map(|u| (0..u).map(move |w| (u, w))).collect(); shuffle(&mut cs, &mut r);
        let mut m = 0;
        for (i, &(u, w)) in cs.iter().enumerate() { if add(&cfg, &mut st, &mut g, u, w) { m += 1; } if i % 151 == 150 { cross(&cfg, &st, &mut g, &mut ps); } }
        cross(&cfg, &st, &mut g, &mut ps); runs += 1; if n == 48 { sum += m; mx = mx.max(m); }
    } } }
    println!("random partial graphs: {} built, {} edge tests compared, largest at n=48 had {} edges", runs, ps.xchecks - x0, mx); let _ = sum;
    println!("PLANT OK: descents={} state checks={} edge cross-checks={} failures=0 time={:.0}s", ps.descents, ps.checks, ps.xchecks, t0.elapsed().as_secs_f64());
}

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.get(0).map(|s| s.as_str()) {
        Some("run") => cmd_run(&a[1..]),
        Some("plant") => cmd_plant(&a[1..]),
        _ => println!("usage: ddx run n d threads target [sample limit class]"),
    }
}
