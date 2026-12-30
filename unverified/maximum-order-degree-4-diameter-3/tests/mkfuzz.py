# Build a planted-solution test around the exact source of an engine file: python mkfuzz.py ../w9.rs fuzz9.rs [mutation]
import sys
s=open(sys.argv[1]).read(); mut=sys.argv[3] if len(sys.argv)>3 else ''
NEWSIG='lim: i64, res: &mut Vec<u64>) -> bool' in s # engines from w24 on: enumerate has one more argument
assert s.count("fn main() {")==1
MUT={ # deliberate faults: the test must catch each of them
 'r4x':("if t - (un & !w.b3[x]).count_ones() as i32 > c.f { return false }","if t - (un & !w.b3[x]).count_ones() as i32 >= c.f { return false }"),
 'r4y':("t += 1 + w.deg[z] - pc(w.b1[z] & nw) } } if t as i32 > c.f","t += 1 + w.deg[z] - pc(w.b1[z] & nw & !w.b1[y]) + 1 } } if t as i32 > c.f"),
 'r4u':("s[u] + pc(o & (w.b3[u] | w.b1[x])) > w.lim[u]","s[u] + pc(o) > w.lim[u]"),
 'r3':("if op & (op - 1) == 0 { force.push","if op & (op - 1) == 0 || op.count_ones() == 2 { force.push"),
 'dem':("let t = cand[x] & q; if t == 0","let t = cand[x] & q & !(1 << u); if t == 0"),
 'dem2':("let mut b = p1[v] | (1 << v); bits!(p1[v], u, { b |= p1[u]; }); q2[v] = b;","let mut b = p1[v] | (1 << v); bits!(a[v], u, { b |= p1[u]; }); q2[v] = b;"),
 'order':("if s.fr >> y & 1 == 1 && s.fr & ((1u64 << y) - 1) & !st != 0 { continue }","if s.fr >> y & 1 == 1 && s.fr & ((1u64 << y) - 1) != 0 { continue }"),
 'r7':("let ns = cand[s] & (p1[u] | 1 << u);","let ns = cand[s] & p1[u];"),
 'r7b':("else if ns == 0 && ps & (ps - 1) == 0","else if ns.count_ones() < 2 && ps & (ps - 1) == 0"),
 'r1':("if (pc(cand[x]) as usize) < c.d - w.deg[x] as usize { dead = true; break }","if (pc(cand[x]) as usize) <= c.d - w.deg[x] as usize { dead = true; break }"),
 'cov':("if cov >> y & 1 == 1 { continue }","if cov != 0 { inter &= cov; continue }"),
 'dem13':("let e = a[x] & q; let t = cand[x] & q;","let e = a[x] & q; let t = cand[x] & q & !(1 << u);"),
 't1':("let t1 = above(&s, 0, c.f - 1);","let t1 = above(&s, 0, c.f - 2);"),
 't2':("t2 = above(&s, 0, c.f - 2);","t2 = above(&s, 0, c.f - 4);"),
 'two':("two[u] | one[u] & !p1[x]","one[u] & !p1[x]"),
 'bad':("if h == 1 { let z = ys[0];","if h >= 1 { let z = ys[0];"),
 'sure':("w.sure = [0; N];","if w.nodes % 3 == 0 { w.sure = [0; N]; }"),
 'q1':("if k != 1 || z & on != 0 { return false }","if z & on != 0 || k == 1 && a[x].count_ones() == 1 { return false }"),
 'q2':("if ox && oy { return false }","if ox || oy { return false }"),
 'q3':("if c.q4 == 3 { a[v] } else { w.b2[v] }","if c.q4 == 3 { w.b2[v] } else { w.b3[v] }"),
 'q4':("w.b1[ys[i]] | w.b2[ys[i]] & w.on4","w.b2[ys[i]]"),
 'q5':("if z & on & !cyc[v] != 0 { bad = true }","if z & on != 0 { bad = true }"),
 'f1':("2 => w.b1[v], _ => w.b2[v] }","2 => w.b2[v], _ => w.b3[v] }"),
 'f2':("if fx && fy ||","if fx || fy ||"),
 'f3':("t |= (s[i] > l[i]) as u8","t |= (s[i] > 0 && s[i] >= l[i]) as u8"),
 'f4':("fn zone(c: &Cfg, w: &Work, v: usize) -> u64 { !(1 << v) &","fn zone(c: &Cfg, w: &Work, v: usize) -> u64 { !0 &"),
 's1':("if q > 0 { h = h.wrapping_add(mix(q * 1000 + t)); }","h = h.wrapping_add(mix(q * 1000 + t));"),
 's2':("let m = a[b] & s2; if m != 0 { let g = m.count_ones() as u64;","let m = a[b] & s2; if m != 0 { let g = a[b].count_ones() as u64;"),
 's3':("if banned(c, &b, v) { bad = true }","if banned(c, &b, v) || w.deg[v] == 4 { bad = true }"),
 'fresh':("for _ in 0..m { if t != 0","for _ in 0..1 { if t != 0"),
 'inter':("if t == 0 { force.push((x, y)); } else { inter &= t; }","if t == 0 || t.count_ones() > 9 || inter.count_ones() == 1 { force.push((x, y)); } else { inter &= t; }"),
}
if mut:
    a,b=MUT[mut]; assert s.count(a)==1,(mut,s.count(a)); s=s.replace(a,b)
reset='bad: Vec<Adj>' in s
s=s.replace("fn main() {","#[allow(dead_code)]\nfn engine_main() {")
s+='''
struct Rng(u64); impl Rng { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) } fn k(&mut self, k: usize) -> usize { ((self.n() >> 32) as usize * k) >> 32 } }
fn girth_pent(n: usize, a: &Adj) -> (u32, usize) { // girth (3,4,5,6=six or more) and the largest number of pentagons at a vertex, by plain counting
    for v in 0..n { let mut t = false; bits!(a[v], u, { if a[v] & a[u] != 0 { t = true } }); if t { return (3, 0) } }
    for v in 0..n { for u in 0..v { if (a[v] & a[u]).count_ones() >= 2 { return (4, 0) } } }
    let mut mx = 0; for v in 0..n { let mut p = 0; bits!(a[v], x, { bits!(a[x] & !(1 << v), y, { bits!(a[y] & !(1 << x | 1 << v), z, { p += (a[z] & a[v] & !(1 << x | 1 << y)).count_ones(); }); }); }); mx = mx.max(p as usize / 2) }
    (if mx == 0 { 6 } else { 5 }, mx)
}
fn main() {
    let v: Vec<String> = std::env::args().collect(); let secs: f64 = v[2].parse().unwrap(); let th: usize = v[3].parse().unwrap(); let seed: u64 = v[4].parse().unwrap();
    let mut gs: Vec<(usize, usize, Adj)> = vec![];
    for l in std::fs::read_to_string(&v[1]).unwrap().lines() { let t: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); if t.len() < 3 { continue } let (n, d) = (t[0] as usize, t[1] as usize); let mut a = [0u64; N]; for i in 0..n { a[i] = t[2 + i] }
        for x in 0..n { assert!(a[x].count_ones() as usize == d && a[x] >> x & 1 == 0); let mut b = 1u64 << x; for _ in 0..3 { let mut z = b; bits!(b, u, { z |= a[u]; }); b = z } assert!(b == (1u64 << n) - 1); bits!(a[x], y, { assert!(a[y] >> x & 1 == 1); }); } gs.push((n, d, a)); }
    let bad = AtomicUsize::new(0); let tot: Vec<AtomicU64> = (0..12).map(|_| AtomicU64::new(0)).collect(); let t0 = Instant::now();
    std::thread::scope(|sc| { for ti in 0..th { let (gs, bad, tot, t0) = (&gs, &bad, &tot, &t0); sc.spawn(move || { let mut r = Rng(seed.wrapping_mul(7919).wrapping_add(ti as u64 * 104729 + 1)); let mut w = Work::new(); for _ in 0..20 { r.n(); }
        while t0.elapsed().as_secs_f64() < secs && bad.load(Ordering::Relaxed) < 20 {
            let (n, d, g0) = gs[r.k(gs.len())]; let mut p: Vec<usize> = (0..n).collect(); for i in (1..n).rev() { p.swap(i, r.k(i + 1)) } let mut g = [0u64; N]; for x in 0..n { bits!(g0[x], y, { g[p[x]] |= 1 << p[y]; }); }
            let (gi, mx) = girth_pent(n, &g);
            // every case whose promise this graph keeps
            let mut cs: Vec<String> = vec!["any3".into()]; if gi >= 4 { cs.push("any4".into()) } if gi >= 5 { cs.push("any5".into()); for _ in 0..2 { cs.push(format!("p{}", mx)) } if mx < 6 { cs.push(format!("p{}", mx + 1)) } }
            /*QCASE*/ if gi == 4 { let mut q: Vec<u64> = vec![]; for x in 0..n { for y in 0..x { let z = g[x] & g[y]; bits!(z, p, { bits!(z & ((1u64 << p) - 1), t, { let s = 1u64 << x | 1 << y | 1 << p | 1 << t; if !q.contains(&s) { q.push(s) } }); }); } }
                let mut dm = 9; for i in 0..q.len() { for j in 0..i { let mut b = q[i]; let mut k = 0; while b & q[j] == 0 { let mut z = b; bits!(b, u, { z |= g[u]; }); b = z; k += 1 } dm = dm.min(k) } }
                let name = if q.len() == 1 { "c4s" } else { ["m0", "m1", "m2", "m3"][dm] }; if SPLIT { for _ in 0..3 { cs.push(name.into()) } tot[match name { "c4s" => 5, "m0" => 6, "m1" => 7, "m2" => 8, _ => 9 }].fetch_add(1, Ordering::Relaxed); } }
            /*PCASE*/ if gi == 5 && SPLIT5 { let mut fu = 0u64; for v in 0..n { let mut p = 0; bits!(g[v], x, { bits!(g[x] & !(1 << v), y, { bits!(g[y] & !(1 << x | 1 << v), z, { p += (g[z] & g[v] & !(1 << x | 1 << y)).count_ones(); }); }); }); if p as usize / 2 == mx { fu |= 1 << v } }
                let mut dm = 9; bits!(fu, v, { let mut b = 1u64 << v; let mut k = 0; while k < 4 && b & fu & !(1 << v) == 0 { let mut z = b; bits!(b, u, { z |= g[u]; }); b = z; k += 1 } dm = dm.min(k) });
                let t = if fu.count_ones() == 1 { "s" } else { ["", "d1", "d2", "d3"][dm] }; for _ in 0..4 { cs.push(format!("p{}{}", mx, t)) } tot[match t { "s" => 5, "d1" => 6, "d2" => 7, _ => 8 }].fetch_add(100_000_000, Ordering::Relaxed); }
            let case = cs[r.k(cs.len())].clone(); let mut c = config(n, d, &case); /*BANS*/
            // partial state: random edges, or complete stars around a growing set (the shape the search really visits), or a mixture
            let mut a = [0u64; N]; let kind = r.k(3); let target = r.k(n * d / 2 + 1);
            if kind != 0 { let mut sat = 0u64; let mut fr = 1u64 << r.k(n); while edges(n, &a) < target && fr != 0 { let mut i = r.k(fr.count_ones() as usize); let mut x = 0; bits!(fr, q, { if i == 0 { x = q; i = 999 } else { i = i.wrapping_sub(1).min(998) } }); put(&mut a, x, g[x]); sat |= 1 << x; fr = 0; for q in 0..n { if a[q] != 0 && sat >> q & 1 == 0 { fr |= 1 << q } } } }
            if kind != 1 { let ex = if kind == 0 { target } else { r.k(8) }; for _ in 0..ex { let x = r.k(n); let mut i = r.k(d); bits!(g[x], y, { if i == 0 { a[x] |= 1 << y; a[y] |= 1 << x; } i = i.wrapping_sub(1); }); } }
            if case == "c4s" { for x in 0..n { for y in 0..x { let z = g[x] & g[y]; if z.count_ones() == 2 { bits!(z, p, { for q in [x, y] { a[q] |= 1 << p; a[p] |= 1 << q; } }); } } } } // HOLD: this case starts with its 4-cycle in place
            /*RESET*/ let mut cand = full_cand(&c, &a); let steps = 1 + r.k(4); // CHAIN: like the search, go on from the propagated state with the solution's own star at some vertex
            'chain: for step in 0..steps { if step > 0 { let fv = w.free; if fv == 0 { break } let mut i = r.k(fv.count_ones() as usize); let mut x = 0; bits!(fv, q, { if i == 0 { x = q; i = 999 } else { i = i.wrapping_sub(1).min(998) } }); let s = g[x] & !a[x]; put(&mut a, x, s); cand[x] = 0; for v in 0..n { cand[v] &= !(1 << x) } }
            let before = a; let res = propagate(&c, &mut a, &mut cand, &mut w); tot[0].fetch_add(1, Ordering::Relaxed);
            let mut why = String::new();
            if res == Res::Dead { why = "killed a state that has a solution".into() } else {
                for x in 0..n { if a[x] & !g[x] != 0 { why = format!("forced a wrong edge at {}", x) } if g[x] & !(a[x] | cand[x]) != 0 { why = format!("lost an edge at {}", x) } }
                tot[1].fetch_add((edges(n, &a) - edges(n, &before)) as u64, Ordering::Relaxed);
                if res == Res::Done { tot[2].fetch_add(1, Ordering::Relaxed); }
                else if why.is_empty() { // the solution's own star must be among the listed completions of every vertex (untouched vertices renamed to the lowest ones)
                    let ex = (0..n).map(|x| cand[x].count_ones() as usize).sum::<usize>(); let ex2 = n * (n - 1) - 2 * edges(n, &a); tot[3].fetch_add((ex2 - ex.min(ex2)) as u64, Ordering::Relaxed); // excluded pairs, all checked above
                    let fv = w.free & !w.fresh; bits!(fv, x, { let mut l = vec![]; let m = d - w.deg[x] as usize; if m >= 3 && r.k(4) != 0 { continue } let ok = enumerate(&c, &a, &w, cand[x], x, usize::MAX, &mut l); let s = g[x] & !a[x]; let q = (s & w.fresh).count_ones(); let mut t = s & !w.fresh; let mut z = cand[x] & w.fresh; for _ in 0..q { t |= z & z.wrapping_neg(); z &= z - 1; }
                        if !ok || !l.contains(&t) { why = format!("star of {} missing", x) } tot[4].fetch_add(1, Ordering::Relaxed); });
                } }
            let stop = !why.is_empty() || res != Res::Open;
            if !why.is_empty() { if bad.fetch_add(1, Ordering::Relaxed) < 3 { println!("VIOLATION n={} d={} case={} edges={} step={} : {}", n, d, case, edges(n, &before), step, why) } }
            if stop { break 'chain } }
        } }); } });
    let g = |i: usize| tot[i].load(Ordering::Relaxed);
    println!("FUZZ graphs {} states {} forced-edges {} solved-outright {} exclusions {} stars {} violations {} {:.0}s | draws of type c4s {} m0 {} m1 {} m2 {} m3 {} | pks {} d1 {} d2 {} d3 {}", gs.len(), g(0), g(1), g(2), g(3), g(4), bad.load(Ordering::Relaxed), t0.elapsed().as_secs_f64(), g(5) % 100_000_000, g(6) % 100_000_000, g(7) % 100_000_000, g(8) % 100_000_000, g(9), g(5) / 100_000_000, g(6) / 100_000_000, g(7) / 100_000_000, g(8) / 100_000_000);
}
'''
s+=('const SPLIT5: bool = true;' if 'q5: u8' in s else 'const SPLIT5: bool = false;')
s+=('const SPLIT: bool = true;' if 'q4: u8' in s else 'const SPLIT: bool = false;')
s=s.replace('/*RESET*/','for t in w.bad.iter_mut() { *t = [0; N] }' if reset else '')
if 'fn sig(' in s: # typed runs: forbid every type that no full vertex of the planted graph has
    s=s.replace('/*BANS*/','if case.ends_with(\'t\') { let k = c.plim as usize; if k < types.len() { let mut have: Vec<u64> = vec![]; for v in 0..n { let mut p = 0; bits!(g[v], x, { bits!(g[x] & !(1 << v), y, { bits!(g[y] & !(1 << x | 1 << v), z, { p += (g[z] & g[v] & !(1 << x | 1 << y)).count_ones(); }); }); }); if p as usize / 2 == k { have.push(sig(&g, v)) } } for &h in &types[k] { if !have.contains(&h) && c.nb < 64 { c.ban[c.nb] = h; c.nb += 1 } } tot[10].fetch_add(1, Ordering::Relaxed); tot[11].fetch_add(c.nb as u64, Ordering::Relaxed); } }')
    s=s.replace('            /*PCASE*/','            if gi == 5 && mx <= 5 { for _ in 0..6 { cs.push(format!("p{}t", mx)) } }\n            /*PCASE*/')
    s=s.replace('    let bad = AtomicUsize::new(0); let tot','    let types: Vec<Vec<u64>> = (0..6).map(|k| if k == 0 { vec![] } else { let mut t: Vec<u64> = start_states(&config(40, 4, &format!("p{}", k)), &format!("p{}", k)).iter().map(|a| sig(a, 0)).collect(); t.sort_unstable(); t.dedup(); t }).collect(); println!("types per k: {:?}", types.iter().map(|t| t.len()).collect::<Vec<_>>());\n    let bad = AtomicUsize::new(0); let tot').replace('let (gs, bad, tot, t0) = (&gs, &bad, &tot, &t0);','let (gs, bad, tot, t0, types) = (&gs, &bad, &tot, &t0, &types);')
    s=s.replace('    println!("FUZZ graphs','    println!("typed draws {} with {} forbidden types in all", g(10), g(11));\n    println!("FUZZ graphs')
if NEWSIG: s=s.replace('x, usize::MAX, &mut l)','x, usize::MAX, i64::MAX, &mut l)')
open(sys.argv[2],'w').write(s)
