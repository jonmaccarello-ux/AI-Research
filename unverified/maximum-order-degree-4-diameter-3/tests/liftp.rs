// liftp q m k secs seed : random search (simulated annealing) for 4-regular graphs of diameter <= 3 and girth >= 5 on n = q*m vertices with a rotation of order m,
// in which the largest number of pentagons through a vertex is exactly k. Output: "n 4 mask0 mask1 ..." (one line per graph, the format of sols*.txt).
use std::time::Instant;
struct R(u64); impl R { fn n(&mut self) -> u64 { self.0 ^= self.0 << 13; self.0 ^= self.0 >> 7; self.0 ^= self.0 << 17; self.0.wrapping_mul(0x2545F4914F6CDD1D) >> 11 } fn k(&mut self, k: usize) -> usize { (self.n() % k as u64) as usize } fn f(&mut self) -> f64 { self.n() as f64 / (1u64 << 53) as f64 } }
type E = (usize, usize, usize);
fn build(q: usize, m: usize, e: &[E]) -> Option<Vec<u64>> { let mut a = vec![0u64; q * m];
    for &(x, y, s) in e { for i in 0..m { let (u, v) = (x * m + i, y * m + (i + s) % m); if u == v || a[u] >> v & 1 == 1 { return None } a[u] |= 1 << v; a[v] |= 1 << u; } } Some(a) }
fn cost(q: usize, m: usize, a: &[u64], k: usize) -> (u32, usize) { let n = q * m; let mut c = 0; let mut mx = 0;
    for o in 0..q { let v = o * m; let b1 = a[v]; let mut b2 = 0; let mut t = b1; while t != 0 { b2 |= a[t.trailing_zeros() as usize]; t &= t - 1 } let mut b3 = 0; t = b2; while t != 0 { b3 |= a[t.trailing_zeros() as usize]; t &= t - 1 }
        let n2 = b2 & !b1 & !(1 << v); let mut p = 0; t = n2; while t != 0 { p += (a[t.trailing_zeros() as usize] & n2).count_ones(); t &= t - 1 } let p = (p / 2) as usize;
        let miss = n as u32 - (b1 | b2 | b3 | 1 << v).count_ones(); mx = mx.max(p); c += 4 * miss + 3 * (12 - n2.count_ones()) + if p > k { 2 * (p - k) as u32 } else { 0 }; }
    (c, mx) }
fn main() { let v: Vec<usize> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect(); let (q, m, k, secs, seed) = (v[0], v[1], v[2], v[3], v[4]); let mut r = R(seed as u64 * 7919 + 12345); for _ in 0..20 { r.n(); }
    let t0 = Instant::now(); let mut found = 0; let mut best = 9999; let mut starts = 0; assert!(2 * q * m % m == 0);
    while t0.elapsed().as_secs() < secs as u64 { // random start: each orbit has 4 edge ends, paired at random
        let mut ends: Vec<usize> = (0..4 * q).map(|i| i / 4).collect(); for i in (1..4 * q).rev() { let j = r.k(i + 1); ends.swap(i, j) }
        let mut e: Vec<E> = ends.chunks(2).map(|c| (c[0], c[1], r.k(m))).collect(); let mut a = match build(q, m, &e) { Some(a) => a, None => continue }; starts += 1;
        let (mut c, mut mx) = cost(q, m, &a, k); let steps = 400_000; 
        for s in 0..steps { let tmp = 3.5 * (1.0 - s as f64 / steps as f64) + 0.35; let old = e.clone(); let i = r.k(e.len());
            if r.k(3) == 0 { e[i].2 = r.k(m) } else { let j = r.k(e.len()); if i == j { continue } let (x, y) = (e[i], e[j]); if r.k(2) == 0 { e[i] = (x.0, y.0, r.k(m)); e[j] = (x.1, y.1, r.k(m)) } else { e[i] = (x.0, y.1, r.k(m)); e[j] = (x.1, y.0, r.k(m)) } }
            match build(q, m, &e) { None => { e = old; } Some(b) => { let (c2, mx2) = cost(q, m, &b, k); if c2 <= c || r.f() < ((c as f64 - c2 as f64) / tmp).exp() { a = b; c = c2; mx = mx2; } else { e = old } } }
            if c < best { best = c } if c == 0 { if mx == k { println!("{} 4 {}", q * m, a.iter().map(|x| x.to_string()).collect::<Vec<_>>().join(" ")); found += 1; } break } }
    }
    eprintln!("q={} m={} n={} k={}: starts {} found {} best cost {}", q, m, q * m, k, starts, found, best); }
