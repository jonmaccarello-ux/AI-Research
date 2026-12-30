# python mkrec.py ../w19.rs rec19.rs : plant a large graph, give the complete search only part of it, and demand that it finds the graph
import sys
s=open(sys.argv[1]).read(); s=s.replace("fn main() {","#[allow(dead_code)]\nfn engine_main() {").replace('println!("GRAPH','if false { println!("GRAPH').replace('&s[..n]); }','&s[..n]); } FOUND.lock().unwrap().push(canon(n, s)); }')
s=s.replace('    println!(" profile','    if std::env::var("SHOW").is_ok() { println!(" profile').replace('t0.elapsed().as_secs_f64());\n    [classes','t0.elapsed().as_secs_f64()); }\n    [classes')
s+='''
static FOUND: Mutex<Vec<Hash>> = Mutex::new(vec![]);
struct Rng(u64); impl Rng { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) } fn k(&mut self, k: usize) -> usize { ((self.n() >> 32) as usize * k) >> 32 } }
fn pents(n: usize, g: &Adj, v: usize) -> usize { let _ = n; let mut p = 0; bits!(g[v], x, { bits!(g[x] & !(1 << v), y, { bits!(g[y] & !(1 << x | 1 << v), z, { p += (g[z] & g[v] & !(1 << x | 1 << y)).count_ones(); }); }); }); p as usize / 2 }
fn main() { // rec solutions secs seed edges : start = the case's own start structure in the planted graph + whole stars up to `edges` edges
    let v: Vec<String> = std::env::args().collect(); let secs: f64 = v[2].parse().unwrap(); let mut r = Rng(v[3].parse::<u64>().unwrap() * 7919 + 1); for _ in 0..20 { r.n(); } let want: usize = v[4].parse().unwrap(); LOOK.store(2, Ordering::Relaxed);
    let mut gs: Vec<(usize, usize, Adj)> = vec![]; for l in std::fs::read_to_string(&v[1]).unwrap().lines() { let t: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); if t.len() < 3 { continue } let mut a = [0u64; N]; for i in 0..t[0] as usize { a[i] = t[2 + i] } gs.push((t[0] as usize, t[1] as usize, a)); }
    let t0 = Instant::now(); let (mut runs, mut miss, mut extra, mut cl) = (0, 0, 0, 0u64); let mut by: HashMap<String, usize> = HashMap::new();
    while t0.elapsed().as_secs_f64() < secs { let (n, d, g0) = gs[r.k(gs.len())]; if n * d / 2 < want { continue }
        let mut p: Vec<usize> = (0..n).collect(); for i in (1..n).rev() { p.swap(i, r.k(i + 1)) } let mut g = [0u64; N]; for x in 0..n { bits!(g0[x], y, { g[p[x]] |= 1 << p[y]; }); }
        let tri = (0..n).any(|x| { let mut t = false; bits!(g[x], y, { if g[x] & g[y] != 0 { t = true } }); t }); let sq: Vec<(usize, usize)> = (0..n).flat_map(|x| (0..x).map(move |y| (x, y))).filter(|&(x, y)| (g[x] & g[y]).count_ones() > 1).collect();
        let mut a = [0u64; N]; let c; let case;
        if tri { case = "c3".to_string(); c = config(n, d, "c3"); let x = (0..n).find(|&x| { let mut t = false; bits!(g[x], y, { if g[x] & g[y] != 0 { t = true } }); t }).unwrap(); put(&mut a, x, g[x]); bits!(g[x], y, { let z = g[x] & g[y]; if z != 0 { put(&mut a, y, z); } }); }
        else if !sq.is_empty() && r.k(4) != 0 { /*MCASE*/ let mut qs: Vec<[usize; 4]> = vec![]; for &(x, y) in &sq { let z = g[x] & g[y]; bits!(z, p, { bits!(z & ((1u64 << p) - 1), t, { let q = [x, p, y, t]; let k = |q: &[usize; 4]| q.iter().fold(0u64, |m, &v| m | 1 << v); if !qs.iter().any(|w| k(w) == k(&q)) { qs.push(q) } }); }); }
            let ring = |a: &mut Adj, q: &[usize; 4]| for i in 0..4 { put(a, q[i], 1 << q[(i + 1) % 4]) };
            if qs.len() == 1 { case = "c4s".to_string(); ring(&mut a, &qs[0]); let x = qs[0][r.k(4)]; put(&mut a, x, g[x]); }
            else { let bfs = |s: usize| { let mut dd = [99usize; N]; dd[s] = 0; let mut q = vec![s]; let mut i = 0; while i < q.len() { let v = q[i]; i += 1; bits!(g[v], u, { if dd[u] == 99 { dd[u] = dd[v] + 1; q.push(u) } }); } dd };
                let mut l: Vec<(usize, usize, usize)> = vec![]; for i in 0..qs.len() { for j in 0..i { for &x in &qs[i] { let dd = bfs(x); for &y in &qs[j] { l.push((dd[y], i * 100 + j, x * 100 + y)) } } } } let mn = l.iter().map(|t| t.0).min().unwrap(); l.retain(|t| t.0 == mn); if mn == 0 { // at least one pair and shared vertex must give a listed start state; use a random such one
                    let cc = config(n, d, "m0"); let st: Vec<Hash> = start_states(&cc, "m0").iter().map(|z| canon(n, z)).collect(); l.retain(|t| { let mut b = [0u64; N]; ring(&mut b, &qs[t.1 / 100]); ring(&mut b, &qs[t.1 % 100]); put(&mut b, t.2 / 100, g[t.2 / 100]); st.contains(&canon(n, &b)) }); assert!(!l.is_empty(), "no start state fits this m0 graph"); }
                let t = l[r.k(l.len())]; ring(&mut a, &qs[t.1 / 100]); ring(&mut a, &qs[t.1 % 100]); let (x, y) = (t.2 / 100, t.2 % 100);
                if mn == 0 { put(&mut a, x, g[x]); } else { let dd = bfs(y); let mut v = x; while v != y { let mut nx = N; bits!(g[v], u, { if dd[u] + 1 == dd[v] { nx = u } }); put(&mut a, v, 1 << nx); v = nx } }
                case = format!("m{}", mn); }
            c = config(n, d, &case);
            // the partial start must be one of the listed start states
            let h = canon(n, &a); assert!(start_states(&c, &case).iter().any(|z| canon(n, z) == h), "start state missing for {}", case); }
        else if !sq.is_empty() { case = "c4".to_string(); c = config(n, d, "c4"); let (x, y) = sq[r.k(sq.len())]; put(&mut a, x, g[x]); put(&mut a, y, g[x] & g[y]); }
        else { let q: Vec<usize> = (0..n).map(|v| pents(n, &g, v)).collect(); let k = *q.iter().max().unwrap(); let full: Vec<usize> = (0..n).filter(|&v| q[v] == k).collect();
            if k == 0 || k > 5 { case = format!("p{}", k); c = config(n, d, &case); let x = full[r.k(full.len())]; put(&mut a, x, g[x]); bits!(g[x], y, { put(&mut a, y, g[y]); }); let s2 = { let mut b = 0u64; bits!(g[x], y, { b |= g[y]; }); b & !(1 << x) }; bits!(s2, y, { put(&mut a, y, g[y] & s2); }); }
            else { case = format!("p{}t", k); let cc = config(n, d, &case); let mut st = start_states(&cc, &case); for i in (1..st.len()).rev() { st.swap(i, r.k(i + 1)) } let mut ts: Vec<u64> = vec![]; for z in &st { let h = sig(z, 0); if !ts.contains(&h) { ts.push(h) } } // a random order of the types
                let i = (0..ts.len()).find(|&i| full.iter().any(|&v| sig(&g, v) == ts[i])).expect("type of a full vertex not in the list"); let mut c1 = cc; for j in 0..i.min(64) { c1.ban[j] = ts[j]; c1.nb = j + 1; } c = c1;
                let fs: Vec<usize> = full.into_iter().filter(|&v| sig(&g, v) == ts[i]).collect(); let x = fs[r.k(fs.len())]; put(&mut a, x, g[x]); bits!(g[x], y, { put(&mut a, y, g[y]); }); let s2 = { let mut b = 0u64; bits!(g[x], y, { b |= g[y]; }); b & !(1 << x) }; bits!(s2, y, { put(&mut a, y, g[y] & s2); });
                // the partial start must be one of the listed start states of that type (up to isomorphism)
                let h = canon(n, &a); assert!(st.iter().any(|z| sig(z, 0) == ts[i] && canon(n, z) == h), "start state missing"); } }
        while edges(n, &a) < want { let fr: Vec<usize> = (0..n).filter(|&x| a[x] != 0 && a[x] != g[x]).collect(); if fr.is_empty() { break } let x = fr[r.k(fr.len())]; put(&mut a, x, g[x]); }
        FOUND.lock().unwrap().clear(); let q = run(&c, &case, "0/1", &[a], 1, 3_000_000); let f = FOUND.lock().unwrap().clone(); runs += 1; cl += q[0]; *by.entry(format!("n{} {}", n, case)).or_insert(0) += 1; if !f.contains(&canon(n, &g)) { miss += 1; println!("MISSED n={} case {} from {} edges", n, case, edges(n, &a)); if miss > 5 { break } } extra += f.len().saturating_sub(1);
    }
    let mut b: Vec<_> = by.into_iter().collect(); b.sort(); println!("RECOVER runs {} missed {} other graphs found {} classes {} {:.0}s | {}", runs, miss, extra, cl, t0.elapsed().as_secs_f64(), b.iter().map(|x| format!("{}:{}", x.0, x.1)).collect::<Vec<_>>().join(", "));
}
'''
open(sys.argv[2],'w').write(s)
