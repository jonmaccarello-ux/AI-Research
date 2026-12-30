// star_f2 - second independent engine: d-regular graphs (d = 3, 4) of diameter <= 3 on n <= 56 vertices.
//
// A state is a partial graph (edges certainly present); the search is breadth first by number of edges, with isomorph rejection. A state is
// closed (rules that remove impossible edges and stars or force edges), then branches on a whole star of one vertex: every completion contains
// exactly one star at x, so nothing has to be remembered about excluded edges, and merging isomorphic states loses nothing.
//
// All rules, their proofs and the tests are in notes_f2.txt; "[3.5]" etc. in front of a function are the numbers of the rules used there.
// A production run (command run without slow=1) uses: cases, legal, search, expand5, close5, close6, K5, L5, Tb, iso, Level, save, load, bfs_ok.
// The older closure of star_f1 (Work, Tab, Lists, build, exact, close, expand) is kept for the comparisons cmp, cmp2, cmp3, for test and for slow=1.
//
//  W(v) = number of non-backtracking walks of length 0..3 from v, r(v) = W(v) - |B3(v)|, f = Moore bound - n.
//  Adding edges never lowers r; a d-regular graph has diameter <= 3 iff r(v) <= f for all v.
//  W(v) depends on degrees only: with s(a) = sum over neighbours b of a of (deg b - 1),
//  W(v) = 1 + deg v + s(v) + sum over neighbours a of v of s(a) - deg v (deg v - 1).
use std::collections::{BTreeMap, HashMap};
use std::convert::TryInto;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const N: usize = 64;
const Z: usize = 63; // dummy neighbour: no ball, contributes nothing

#[inline(always)]
fn bit(i: usize) -> u64 { 1u64 << (i & 63) }
#[inline(always)]
fn pc(x: u64) -> u32 { x.count_ones() }
#[inline(always)]
fn low(x: u64) -> usize { x.trailing_zeros() as usize }
struct Bits(u64);
impl Iterator for Bits {
    type Item = usize;
    #[inline(always)]
    fn next(&mut self) -> Option<usize> { if self.0 == 0 { None } else { let i = self.0.trailing_zeros() as usize; self.0 &= self.0 - 1; Some(i) } }
}
#[link(name = "kernel32")]
extern "system" { fn GetCurrentProcess() -> isize; fn GetProcessTimes(h: isize, a: *mut u64, b: *mut u64, k: *mut u64, u: *mut u64) -> i32; }
// CPU seconds used by this process (the machine is shared, so wall time says little)
fn cpu() -> f64 { let (mut a, mut b, mut k, mut u) = (0u64, 0u64, 0u64, 0u64); unsafe { GetProcessTimes(GetCurrentProcess(), &mut a, &mut b, &mut k, &mut u); } (k + u) as f64 / 1e7 }
static SPLIT: AtomicU64 = AtomicU64::new(0);
static KST: [AtomicU64; 20] = [const { AtomicU64::new(0) }; 20];
// isomorphism invariant of the pentagons through v (girth >=5): the edges among its second neighbours and the branches they lie in
fn shape(adj: &[u64], v: usize) -> u64 {
    let br: Vec<usize> = Bits(adj[v]).collect(); let mut s2 = 0u64; for &a in &br { s2 |= adj[a]; } s2 &= !bit(v);
    let mut col = [0u64; N]; let mut of = [0usize; N]; let mut inv = 0u64;
    for (i, &a) in br.iter().enumerate() { for b in Bits(adj[a] & s2) { of[b] = i; let t = pc(adj[b] & s2) as u64; if t > 0 { col[b] = mix(t); inv |= bit(b); } } }
    for _ in 0..3 {
        let mut h = [0u64; 4]; for b in Bits(inv) { h[of[b]] = h[of[b]].wrapping_add(mix(col[b])); }
        let mut c2 = col; for b in Bits(inv) { let mut q = 0u64; for z in Bits(adj[b] & inv) { q = q.wrapping_add(mix(col[z] ^ 0x1234)); } c2[b] = mix(col[b].wrapping_mul(5).wrapping_add(mix(h[of[b]]).wrapping_mul(3)).wrapping_add(q)); }
        col = c2;
    }
    let mut e = [[0u64; 4]; 4]; for b in Bits(inv) { for z in Bits(adj[b] & inv) { e[of[b]][of[z]] += 1; } }
    let mut z = 0u64; for b in Bits(inv) { let mut q = 0u64; for z in Bits(adj[b] & inv) { q = q.wrapping_add(mix(e[of[b]][of[z]] + 77).wrapping_mul(mix(col[z]) | 1)); } z = z.wrapping_add(mix(col[b].wrapping_add(q))); } z
}
fn moore(d: usize) -> usize { 1 + d + d * (d - 1) + d * (d - 1) * (d - 1) }

#[derive(Clone, Debug)]
struct Cfg {
    n: usize,
    d: usize,
    f: u8,
    all: u64,
    girth: u8,  // 3 anything, 4 no triangle, 5 no 3-/4-cycle, 6 no 3-/4-/5-cycle
    kmax: u8,   // every vertex on at most kmax pentagons (girth 5 only), 255 = no bound
    look: usize,
    xkid: usize,  // star lists up to this length are tested exactly in children (longer ones wait until the state is expanded)
    rule: u32,    // branching rule: 0 fewest children, 1 slowest growth per edge gained
    stop: usize,  // no further look-ahead once a vertex has at most this many surviving children
    exact: usize, // star lists longer than this are not tested exactly
    dd: bool, dd2: bool, nodd: bool, // sum of smallest wastes
    lt: f64, ab: f64, // no further look-ahead vertex once the growth per edge is below lt; a vertex is given up when its projected growth exceeds ab times the best one
    eps: f64, // random disturbance of the scores (seed rs)
    rs: u64, re: usize, rk: usize, // experiment: up to re edges the branching vertex is taken at random (seed rs) from the rk vertices with the fewest stars
    k0: u64, kb: u64, red: bool, // stars tested exactly in the closure of a child (the state itself is closed completely later); smaller tables for the next look-ahead vertex
    wm: u32, ws: u64, // order of the choices of untouched vertices, seed for ties
    strict: bool, // find the wastes again for every table that lost a star
    lookh: usize, maxh: usize, // demand sets examined, largest size
    quad: u64, // vertices of the one allowed 4-cycle
    qm: u8, // forbidden for 4-cycles: 1 two at one vertex, 2 also two at distance 1, 3 also two at distance 2
    forb: Vec<u64>, // shapes that a vertex with kmax pentagons must not have
    look2: usize, // further vertices to look at, best by ln(stars)/missing edges
    batch: usize, // so many stars are tested exactly before the bit rules get their turn again
    slow: bool,   // use the general evaluator everywhere (cross-check)
    fault: u32, // deliberate faults for testing the tests, 0 = none
}

#[derive(Clone)]
struct St { adj: [u64; N], cand: [u64; N], nb: [[u8; 4]; N], deg: [u8; N], truth: Option<Box<[u64; N]>> }

impl St {
    fn new(c: &Cfg) -> St {
        let mut s = St { adj: [0; N], cand: [0; N], nb: [[Z as u8; 4]; N], deg: [0; N], truth: None };
        for v in 0..c.n { s.cand[v] = c.all & !bit(v); }
        s
    }
    fn link(&mut self, d: usize, x: usize, y: usize) {
        if self.truth.is_some() { self.truth_edge(x, y); }
        self.adj[x] |= bit(y); self.adj[y] |= bit(x);
        self.cand[x] &= !bit(y); self.cand[y] &= !bit(x);
        for &(a, b) in &[(x, y), (y, x)] {
            self.nb[a][self.deg[a] as usize] = b as u8; self.deg[a] += 1;
            if self.deg[a] as usize == d { for z in Bits(self.cand[a]) { self.cand[z] &= !bit(a); } self.cand[a] = 0; }
        }
    }
    fn from_adj(c: &Cfg, a: &[u64]) -> St {
        let mut s = St::new(c);
        for x in 0..c.n { for y in Bits(a[x]) { if y < x { s.link(c.d, y, x); } } }
        s
    }
    fn drop_c(&mut self, x: usize, y: usize) {
        if let Some(t) = &self.truth { if t[x] >> y & 1 == 1 { panic!("TESTFAIL true edge {}-{} dropped", x, y); } }
        self.cand[x] &= !bit(y); self.cand[y] &= !bit(x);
    }
    fn untouched(&self, c: &Cfg) -> u64 { let mut u = 0; for v in 0..c.n { if self.deg[v] == 0 { u |= bit(v); } } u }
    // test mode only: the state may use "any untouched vertex, without loss of generality"; follow it by renaming the truth
    fn truth_edge(&mut self, x: usize, y: usize) {
        let (deg, adj) = (self.deg, self.adj);
        let t = self.truth.as_mut().unwrap();
        if t[x] >> y & 1 == 1 { return; }
        let (x, y) = if deg[y] == 0 { (x, y) } else { (y, x) };
        if deg[y] != 0 { panic!("TESTFAIL false edge {}-{} forced", x, y); }
        let alt = Bits(t[x]).find(|&z| deg[z] == 0 && adj[x] >> z & 1 == 0);
        let z = match alt { Some(z) => z, None => panic!("TESTFAIL false edge {}-{} forced (no untouched partner)", x, y) };
        // swap names y,z in the truth
        let mut m = [0u64; N];
        let p = |v: usize| if v == y { z } else if v == z { y } else { v };
        for v in 0..N { let mut s = 0; for w in Bits(t[v]) { s |= bit(p(w)); } m[p(v)] = s; }
        **t = m;
    }
}

#[derive(PartialEq, Eq, Clone, Copy, Debug)]
enum V { Dead, Solved, Open, Known, Grow }

// ---------- byte vectors (one byte per vertex) ----------
use std::arch::x86_64::*;
#[derive(Clone, Copy)]
struct V2(__m256i, __m256i);
impl V2 {
    #[inline(always)] fn ld(p: &[u8; N]) -> V2 { unsafe { V2(_mm256_loadu_si256(p.as_ptr() as *const __m256i), _mm256_loadu_si256(p.as_ptr().add(32) as *const __m256i)) } }
    #[inline(always)] fn st(self, p: &mut [u8; N]) { unsafe { _mm256_storeu_si256(p.as_mut_ptr() as *mut __m256i, self.0); _mm256_storeu_si256(p.as_mut_ptr().add(32) as *mut __m256i, self.1); } }
    #[inline(always)] fn add(self, o: V2) -> V2 { unsafe { V2(_mm256_add_epi8(self.0, o.0), _mm256_add_epi8(self.1, o.1)) } }
    #[inline(always)] fn sub(self, o: V2) -> V2 { unsafe { V2(_mm256_sub_epi8(self.0, o.0), _mm256_sub_epi8(self.1, o.1)) } }
    #[inline(always)] fn min(self, o: V2) -> V2 { unsafe { V2(_mm256_min_epu8(self.0, o.0), _mm256_min_epu8(self.1, o.1)) } }
    // set of bytes larger than f (unsigned)
    #[inline(always)] fn over(self, f: u8) -> u64 { unsafe {
        let g = _mm256_set1_epi8((f + 1) as i8);
        let a = _mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(self.0, g), self.0)) as u32 as u64;
        let b = _mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_max_epu8(self.1, g), self.1)) as u32 as u64;
        a | b << 32
    } }
    // 0/1 bytes from a set
    #[inline(always)] fn from_set(m: u64) -> V2 { unsafe {
        let sh = _mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3);
        let bt = _mm256_set1_epi64x(0x8040201008040201u64 as i64); let one = _mm256_set1_epi8(1);
        let f = |x: u32| { let v = _mm256_shuffle_epi8(_mm256_set1_epi32(x as i32), sh); _mm256_and_si256(_mm256_cmpeq_epi8(_mm256_and_si256(v, bt), bt), one) };
        V2(f(m as u32), f((m >> 32) as u32))
    } }
}

struct Work {
    nb: [[u8; 4]; N], deg: [u8; N], b1: [u64; N],
    b2: [u64; N], b3: [u64; N], r: [u8; N], s2: [u64; N], p: [u8; N],
    t2: [u64; N], ts: [i32; N], tr: [u8; N],
    p2: Vec<[u8; N]>, // p2[x][v] = number of paths x-.-v of length 2 (girth 3, 4 only)
    inc: Vec<[u8; N]>, pin: Vec<[u8; N]>, idx: Vec<[u16; N]>, // increments of r and of the pentagon counts for single new edges
    wv: Vec<[u8; N]>, xv: Vec<[u8; N]>, qv: Vec<[u8; N]>, yv: Vec<[u8; N]>, // the same for pairs of new edges at one vertex: full values and cross terms
    drch: bool, dr: Vec<[u8; N]>, dx: Vec<[u8; N]>, dsum: [u8; N], bv: [u8; N], dcnt: [u64; 4],
    ls: Lists, dem: Vec<Vec<u64>>, rs: Vec<[u64; N]>, far: [u64; N], acc: [u64; N], ocx: [u64; N], oh: Vec<Vec<u64>>, hs: Vec<u64>, hot: usize,
    closures: u64, probes: u64, passes: u64, inner: u64, why: [u64; 8],
}

impl Work {
    fn new() -> Work {
        Work { nb: [[Z as u8; 4]; N], deg: [0; N], b1: [0; N], b2: [0; N], b3: [0; N], r: [0; N], s2: [0; N], p: [0; N], t2: [0; N], ts: [0; N], tr: [0; N],
            p2: vec![[0; N]; N], inc: Vec::with_capacity(1024), pin: Vec::with_capacity(1024), idx: vec![[0; N]; N], wv: vec![], xv: vec![], qv: vec![], yv: vec![],
            drch: false, dr: vec![[0; N]; N * N], dx: vec![[0; N]; N], dsum: [0; N], bv: [0; N], dcnt: [0; 4],
            ls: Lists::new(), dem: vec![vec![]; N], rs: vec![[0; N]; N], far: [0; N], acc: [0; N], ocx: [0; N], oh: vec![vec![]; N], hs: vec![], hot: N, closures: 0, probes: 0, passes: 0, inner: 0, why: [0; 8] }
    }
    fn load(&mut self, c: &Cfg, s: &St) {
        self.nb = s.nb; self.deg = s.deg; self.deg[Z] = 1; self.b1[Z] = 0;
        for v in 0..c.n { self.b1[v] = s.adj[v] | bit(v); }
    }
    #[inline(always)]
    fn attach(&mut self, x: usize, ys: &[u8]) {
        for &y in ys { let y = y as usize & 63;
            let a = self.deg[x] as usize & 3; self.nb[x][a] = y as u8; self.deg[x] += 1;
            let b = self.deg[y] as usize & 3; self.nb[y][b] = x as u8; self.deg[y] += 1;
            self.b1[x] |= bit(y); self.b1[y] |= bit(x);
        }
    }
    #[inline(always)]
    fn detach(&mut self, x: usize, ys: &[u8]) {
        for &y in ys.iter().rev() { let y = y as usize & 63;
            self.deg[x] -= 1; let a = self.deg[x] as usize & 3; self.nb[x][a] = Z as u8;
            self.deg[y] -= 1; let b = self.deg[y] as usize & 3; self.nb[y][b] = Z as u8;
            self.b1[x] &= !bit(y); self.b1[y] &= !bit(x);
        }
    }
    // r of the graph currently loaded, from the definition: fills t2 (2-balls), t3 (3-balls) and tr
    fn eval(&mut self, c: &Cfg, t3: &mut [u64; N]) {
        let n = c.n;
        for v in 0..n {
            let q = self.nb[v & 63];
            self.t2[v & 63] = self.b1[v & 63] | self.b1[q[0] as usize & 63] | self.b1[q[1] as usize & 63] | self.b1[q[2] as usize & 63] | self.b1[q[3] as usize & 63];
            self.ts[v & 63] = self.deg[q[0] as usize & 63] as i32 + self.deg[q[1] as usize & 63] as i32 + self.deg[q[2] as usize & 63] as i32 + self.deg[q[3] as usize & 63] as i32 - 4;
        }
        self.t2[Z] = 0; self.ts[Z] = 0;
        for v in 0..n {
            let q = self.nb[v & 63];
            let b3 = self.b1[v & 63] | self.t2[q[0] as usize & 63] | self.t2[q[1] as usize & 63] | self.t2[q[2] as usize & 63] | self.t2[q[3] as usize & 63];
            let dg = self.deg[v & 63] as i32;
            let w = 1 + dg + self.ts[v & 63] + self.ts[q[0] as usize & 63] + self.ts[q[1] as usize & 63] + self.ts[q[2] as usize & 63] + self.ts[q[3] as usize & 63] - dg * (dg - 1);
            self.tr[v & 63] = (w - pc(b3) as i32) as u8; t3[v & 63] = b3;
        }
        for v in n..N { self.tr[v] = 0; }
    }
    // pentagons through v in the loaded graph (girth >=5), using t2
    #[inline(always)]
    fn pent(&self, v: usize) -> u32 {
        let s2 = self.t2[v] & !self.b1[v]; let mut k = 0;
        for b in Bits(s2) { k += pc(self.b1[b] & s2) - 1; }
        k / 2
    }
    // data of the present graph used by the formulas below
    fn base(&mut self, c: &Cfg) {
        for v in 0..c.n { self.s2[v] = self.b2[v] & !self.b1[v]; }
        if c.kmax < 255 { self.p = [0; N]; for v in 0..c.n { self.p[v] = self.pent(v) as u8; } }
        if c.girth < 5 {
            for v in 0..c.n { self.p2[v] = [0; N]; for i in 0..self.deg[v] as usize { let a = self.nb[v][i] as usize; for j in 0..self.deg[a] as usize { let b = self.nb[a][j] as usize; if b != v { self.p2[v][b] += 1; } } }
                let mut m = 0; for u in 0..c.n { if self.p2[v][u] > 0 { m |= bit(u); } } self.s2[v] = m; } // girth <5: ends of 2-paths, also when adjacent
        }
    }

    // ----- one new edge xy -----
    // Girth >=5: the graph has girth >=5 and so has the graph with xy. New walks of length <=3 from v end in B2(y) for v=x,
    // B2(x) for v=y, B1(y) for v in N(x), B1(x) for v in N(y), y for v at distance 2 from x, x for v at distance 2 from y;
    // each end is met once, and r grows by the number of ends that were covered before.
    fn one5(&self, c: &Cfg, x: usize, y: usize) -> Option<[u8; N]> {
        let (b3x, b3y) = (self.b3[x], self.b3[y]); let mut v = [0u8; N];
        V2::from_set(self.s2[x] & b3y).add(V2::from_set(self.s2[y] & b3x)).st(&mut v);
        let (b1x, b1y) = (self.b1[x], self.b1[y]);
        for a in Bits(b1x) { v[a] = pc(b1y & self.b3[a]) as u8; } for a in Bits(b1y) { v[a] = pc(b1x & self.b3[a]) as u8; }
        v[x] = pc(self.b2[y] & b3x) as u8; v[y] = pc(self.b2[x] & b3y) as u8;
        if V2::ld(&self.r).add(V2::ld(&v)).over(c.f) != 0 { None } else { Some(v) }
    }
    // waste of the new walks whose first new edge is x->y (girth >=5)
    fn dir5(&self, x: usize, y: usize) -> [u8; N] {
        let mut v = [0u8; N]; V2::from_set(self.s2[x] & self.b3[y]).st(&mut v);
        for a in Bits(self.b1[x] & !bit(x)) { v[a] = pc(self.b1[y] & self.b3[a]) as u8; }
        v[x] = pc(self.b2[y] & self.b3[x]) as u8; v
    }
    fn min_waste(&mut self, c: &Cfg, s: &St, x: usize, unt: u64) -> [u8; N] {
        let m = c.d - s.deg[x] as usize; let mut mn = V2::ld(&[255u8; N]);
        let mem: Vec<usize> = if m == 1 { Bits(singles(s, x, unt)).collect() } else { let t = &self.ls.tab[x]; (0..t.k).map(|i| t.vs[i] as usize).collect() };
        let dv: Vec<[u8; N]> = mem.iter().map(|&y| if unt >> y & 1 == 1 { [0; N] } else { self.dir5(x, y) }).collect(); let mut rk = [0usize; N]; for (i, &y) in mem.iter().enumerate() { rk[y] = i; }
        let mut rs = vec![V2::ld(&[255u8; N]); mem.len()];
        if m == 1 { for v in &dv { mn = mn.min(V2::ld(v)); } for r in rs.iter_mut() { *r = V2::ld(&[0; N]); } }
        else if m == 2 { let t = &self.ls.tab[x]; for i in 0..t.k { let a = V2::ld(&dv[i]); for b in Bits(t.t[i] & above(mem[i])) { let j = rk[b]; let q = V2::ld(&dv[j]); mn = mn.min(a.add(q)); rs[i] = rs[i].min(q); rs[j] = rs[j].min(a); } } }
        else { let t = &self.ls.tab[x]; for i in 0..t.k { let a = V2::ld(&dv[i]); for j in i + 1..t.k { let q = t.t[i * t.k + j] & above(mem[j]); if q == 0 { continue; } let vb = V2::ld(&dv[j]); let ab = a.add(vb); for e in Bits(q) { let l = rk[e]; let ve = V2::ld(&dv[l]); mn = mn.min(ab.add(ve)); rs[l] = rs[l].min(ab); rs[i] = rs[i].min(vb.add(ve)); rs[j] = rs[j].min(a.add(ve)); } } } }
        if c.dd2 { for (i, &y) in mem.iter().enumerate() { let mut o = [0u8; N]; rs[i].st(&mut o); if o[c.n] == 255 { o = [0; N]; } if o != self.dr[x * N + y] { self.dr[x * N + y] = o; self.drch = true; } } }
        let mut o = [0u8; N]; mn.st(&mut o); if o[c.n] == 255 { [0; N] } else { o }
    }
    // new pentagons through xy (girth >=5): x-y-p-z-a-x with z at distance 2 from both
    fn pent_one(&self, x: usize, y: usize) -> [u8; N] {
        let mut v = [0u8; N];
        for z in Bits(self.s2[x] & self.s2[y]) { for u in Bits((self.b1[z] & (self.b1[x] | self.b1[y]) & !bit(z)) | bit(x) | bit(y) | bit(z)) { v[u] += 1; } }
        v
    }
    // Any girth: r after adding the whole star (x;ys). Every new walk is counted at its first new edge.
    fn star_any(&self, x: usize, ys: &[u8]) -> [u8; N] {
        let m = ys.len(); let dx = self.deg[x] as i32 + m as i32; let mut sm = 0u64; for &y in ys { sm |= bit(y as usize); }
        let mut v = V2::ld(&self.r); let px = V2::ld(&self.p2[x]); let mut any = 0u64; let mut sp = self.b1[x];
        for &y in ys { let y = y as usize; v = v.add(px).add(V2::ld(&self.p2[y])).sub(V2::from_set(self.s2[x] & !self.b3[y])); any |= self.s2[y]; sp |= self.b1[y]; }
        let mut o = [0u8; N]; v.sub(V2::from_set(any & !self.b3[x])).st(&mut o);
        for v in Bits(sp) {
            let mut dw = 0i32; let mut a = 0u64;
            if v == x { for &y in ys { let y = y as usize; dw += 1 + self.deg[y] as i32; for c in Bits(self.b1[y] & !bit(y)) { dw += self.deg[c] as i32 - 1 + (sm >> c & 1) as i32; } a |= self.b2[y]; } }
            if self.b1[x] >> v & 1 == 1 && v != x { for &y in ys { let y = y as usize; dw += self.deg[y] as i32 + 1; a |= self.b1[y]; } }
            if sm >> v & 1 == 1 { dw += dx; for c in Bits(self.b1[x] & !bit(x)) { dw += self.deg[c] as i32 - 1; } a |= self.b2[x] | sm; for &y in ys { let y = y as usize; if y != v { dw += self.deg[y] as i32; a |= self.b1[y]; } } }
            for &y in ys { let y = y as usize; if y != v && self.b1[y] >> v & 1 == 1 { dw += dx; a |= self.b1[x] | sm; } }
            let p = self.p2[x][v] as i32; if p > 0 { dw += p * m as i32; a |= sm; }
            for &y in ys { let q = self.p2[y as usize][v] as i32; if q > 0 { dw += q; a |= bit(x); } }
            o[v] = (self.r[v] as i32 + dw - pc(a & !self.b3[v]) as i32) as u8;
        }
        o
    }

    // ----- two new edges xa, xb: what comes on top of the two single increments -----
    // girth >=5: a and b at distance >=4 from x and >=3 from each other
    #[inline(always)]
    fn cross5(&self, x: usize, a: usize, b: usize, o: &mut [u8; N]) {
        let nx = !self.b3[x];
        V2::from_set(self.s2[a] & self.s2[b] & nx).st(o);
        for i in 0..3 { let u = self.nb[a][i] as usize & 63; o[u] = (self.b3[u] >> b & 1) as u8 + ((self.s2[b] & nx) >> u & 1) as u8; }
        for i in 0..3 { let u = self.nb[b][i] as usize & 63; o[u] = (self.b3[u] >> a & 1) as u8 + ((self.s2[a] & nx) >> u & 1) as u8; }
        o[Z] = 0;
        o[x] = pc(self.b2[a] & self.b2[b] & nx) as u8; o[a] = pc(self.b1[b] & self.b3[a]) as u8; o[b] = pc(self.b1[a] & self.b3[b]) as u8;
    }
    // any girth: walks through both new edges, plus ends reached through either edge, minus ends reached only through both
    fn cross_any(&self, x: usize, a: usize, b: usize, o: &mut [u8; N]) {
        V2::from_set(self.s2[a] & self.s2[b] & !self.b3[x]).st(o);
        let (bx, ba, bb) = (bit(x), bit(a), bit(b));
        for v in Bits(self.b1[x] | self.b1[a] | self.b1[b]) {
            let (mut na, mut nb, mut mx, mut w) = (0u64, 0u64, 0u64, 0i32);
            if v == x { na |= self.b2[a]; nb |= self.b2[b]; if self.b1[a] & bb != 0 { w += 2; } }
            if v == a { na |= self.b2[x]; mx |= self.b1[b]; w += 1 + self.deg[b] as i32; }
            if v == b { nb |= self.b2[x]; mx |= self.b1[a]; w += 1 + self.deg[a] as i32; }
            if v != x && self.b1[x] >> v & 1 == 1 { na |= self.b1[a]; nb |= self.b1[b]; }
            if v != a && self.b1[a] >> v & 1 == 1 { na |= self.b1[x] | ba; mx |= bb; w += 1; }
            if v != b && self.b1[b] >> v & 1 == 1 { nb |= self.b1[x] | bb; mx |= ba; w += 1; }
            if self.p2[x][v] > 0 { na |= ba; nb |= bb; }
            if self.p2[a][v] > 0 { na |= bx; } if self.p2[b][v] > 0 { nb |= bx; }
            let t = !self.b3[v];
            o[v] = (w + pc(na & nb & t) as i32 - pc(mx & !(na | nb) & t) as i32) as u8;
        }
    }
    // pentagons x-a-e-c-b using both new edges (girth >=5)
    fn pent_two(&self, x: usize, a: usize, b: usize, o: &mut [u8; N]) {
        *o = [0; N];
        for c in Bits(self.b1[b] & !bit(b) & self.s2[a]) { for u in Bits((self.b1[c] & self.b1[a] & !bit(c)) | bit(x) | bit(a) | bit(b) | bit(c)) { o[u] += 1; } }
    }
    // the same question answered by adding the edges and evaluating the new graph (cross-check)
    fn slow_star(&mut self, c: &Cfg, x: usize, ys: &[u8], pb: bool) -> bool {
        let mut t = [0u64; N]; self.probes += 1; self.attach(x, ys); self.eval(c, &mut t);
        let ok = V2::ld(&self.tr).over(c.f) == 0 && (!pb || (0..c.n).all(|v| self.pent(v) <= c.kmax as u32));
        self.detach(x, ys); ok
    }
    // full values for the pair (x;a,b) into slot k; false if a limit is broken
    #[inline(always)]
    fn pair(&mut self, c: &Cfg, x: usize, a: usize, b: usize, k: usize, pb: bool) -> bool {
        self.probes += 1;
        if self.wv.len() <= k { let m = k + 64; self.wv.resize(m, [0; N]); self.xv.resize(m, [0; N]); self.qv.resize(m, [0; N]); self.yv.resize(m, [0; N]); }
        let (ia, ib) = (self.idx[x][a] as usize, self.idx[x][b] as usize);
        let s = V2::ld(&self.bv).add(V2::ld(&self.inc[ia])).add(V2::ld(&self.inc[ib])).sub(V2::ld(&self.dx[a])).sub(V2::ld(&self.dx[b])).add(V2::ld(&self.dr[a * N + x])).add(V2::ld(&self.dr[b * N + x]));
        if s.over(c.f) != 0 { return false; }
        let mut o = [0u8; N];
        if c.girth >= 5 { self.cross5(x, a, b, &mut o); } else { self.cross_any(x, a, b, &mut o); }
        let t = s.add(V2::ld(&o)); if t.over(c.f) != 0 { return false; }
        self.xv[k] = o; t.st(&mut self.wv[k]);
        if pb {
            let q = V2::ld(&self.p).add(V2::ld(&self.pin[ia])).add(V2::ld(&self.pin[ib])); if q.over(c.kmax) != 0 { return false; }
            self.pent_two(x, a, b, &mut o); let q = q.add(V2::ld(&o)); if q.over(c.kmax) != 0 { return false; }
            self.yv[k] = o; q.st(&mut self.qv[k]);
        }
        true
    }
    // is the triple (x;a,b,e) within the limits? ab, ae, be = slots of its pairs, all of them admissible.
    // Walks use at most two of the new edges, so the pair terms give everything except ends counted off three times.
    #[inline(always)]
    fn triple(&mut self, c: &Cfg, x: usize, a: usize, b: usize, e: usize, ab: usize, ae: usize, be: usize, pb: bool) -> bool {
        self.probes += 1; let ie = self.idx[x][e] as usize;
        let t = V2::ld(&self.wv[ab]).add(V2::ld(&self.inc[ie])).add(V2::ld(&self.xv[ae])).add(V2::ld(&self.xv[be])).sub(V2::ld(&self.dx[e])).add(V2::ld(&self.dr[e * N + x]));
        let ov = t.over(c.f);
        if ov != 0 {
            if c.girth >= 5 {
                // s3 = vertices that reach x through each of the three new edges and not without them: for them the end x was
                // counted off once too often, and for v=x the ends s3 themselves
                let s3 = self.b2[a] & self.b2[b] & self.b2[e] & !self.b3[x];
                if ov & !(s3 | bit(x)) != 0 { return false; }
                let mut o = [0u8; N]; t.sub(V2::from_set(s3)).st(&mut o); o[x] -= pc(s3) as u8; if V2::ld(&o).over(c.f) != 0 { return false; }
            } else if V2::ld(&self.star_any(x, &[a as u8, b as u8, e as u8])).over(c.f) != 0 { return false; }
        }
        !pb || V2::ld(&self.qv[ab]).add(V2::ld(&self.pin[ie])).add(V2::ld(&self.yv[ae])).add(V2::ld(&self.yv[be])).over(c.kmax) == 0
    }
}

macro_rules! dead { ($s:expr, $w:expr, $k:expr, $why:expr) => {{ if $s.truth.is_some() { panic!("TESTFAIL completable state declared dead: {}", $why); } $w.why[$k] += 1; return V::Dead; }} }

// ---------- star tables ----------
// All admissible stars (sets of the m = 2 or 3 remaining neighbours) of a vertex x, as bit matrices over its candidates:
// m=2: t[i] = partners of member i;  m=3: t[i*k+j] = third members for the members i,j. Both are symmetric.
// Vertices with m=1 need no table, their candidate set says it all. Untouched vertices are interchangeable: a star with j
// untouched members is written with the j lowest ones ("canonical").
#[derive(Clone)]
struct Tab { m: usize, k: usize, vs: [u8; N], t: Vec<u64> }
fn low_n(mut u: u64, k: usize) -> u64 { let mut r = 0; for _ in 0..k { if u != 0 { r |= u & u.wrapping_neg(); u &= u - 1; } } r }
#[inline(always)] fn above(a: usize) -> u64 { !((2u64 << a).wrapping_sub(1)) }
impl Default for Tab { fn default() -> Tab { Tab { m: 0, k: 0, vs: [0; N], t: vec![] } } }
impl Tab {
    fn size(&self) -> usize { if self.m == 2 { self.k } else { self.k * self.k } }
    fn rank(&self, y: usize) -> Option<usize> { (0..self.k).find(|&i| self.vs[i] as usize == y) }
    fn set_ranks(&mut self, m: usize, c: u64) { self.m = m; self.k = 0; for y in Bits(c) { self.vs[self.k] = y as u8; self.k += 1; } let z = self.size(); self.t.clear(); self.t.resize(z, 0); }
    fn has(&self, q: u64) -> bool {
        let v: Vec<usize> = Bits(q).collect(); if v.len() != self.m { return false; }
        match (self.rank(v[0]), self.rank(v[1])) { (Some(i), Some(j)) => if self.m == 2 { self.t[i] >> v[1] & 1 == 1 } else { self.t[i * self.k + j] >> v[2] & 1 == 1 }, _ => false }
    }
    fn count(&self) -> usize { let z: u32 = self.t.iter().map(|x| pc(*x)).sum(); z as usize / if self.m == 2 { 2 } else { 6 } }
    fn list(&self) -> Vec<u64> {
        let mut l = vec![];
        for i in 0..self.k { let a = self.vs[i] as usize;
            if self.m == 2 { for b in Bits(self.t[i] & above(a)) { l.push(bit(a) | bit(b)); } }
            else { for j in i + 1..self.k { let b = self.vs[j] as usize; for e in Bits(self.t[i * self.k + j] & above(b)) { l.push(bit(a) | bit(b) | bit(e)); } } } }
        l
    }
    // the table of an earlier state for a later one: `cx` = candidates now, `ln` = neighbours gained since. Members are only the
    // canonical ones, so this may be used only if no untouched member has been touched in between. For m=1 the allowed set is returned.
    fn inherit(&mut self, o: &Tab, m: usize, cx: u64, ln: u64) -> Option<u64> {
        let k = o.k; let g: Vec<usize> = match Bits(ln).map(|y| o.rank(y)).collect::<Option<Vec<usize>>>() { Some(g) => g, None => return None };
        assert!(o.m == m + g.len());
        if m == 1 { return Some(if o.m == 2 { o.t[g[0]] } else { o.t[g[0] * k + g[1]] } & cx); }
        let row = |i: usize| -> u64 { if o.m == 2 { o.t[i] } else if g.len() == 1 { o.t[g[0] * k + i] } else { !0 } };
        let mut ix = [0usize; N]; self.m = m; self.k = 0;
        for i in 0..k { if cx >> o.vs[i] & 1 == 1 && row(i) & cx != 0 { ix[self.k] = i; self.vs[self.k] = o.vs[i]; self.k += 1; } }
        self.t.clear();
        if m == 2 { for i in 0..self.k { self.t.push(row(ix[i]) & cx); } }
        else { for i in 0..self.k { let q = &o.t[ix[i] * k..ix[i] * k + k]; for j in 0..self.k { self.t.push(q[ix[j]] & cx); } } }
        Some(0)
    }
    // no star with two members that are too close to each other by now
    fn apart(&mut self, near: &[u64; N]) {
        let k = self.k; for i in 0..k { let a = self.vs[i] as usize; if self.m == 2 { self.t[i] &= !near[a]; } else { for j in 0..k { let b = self.vs[j] as usize; if near[a] >> b & 1 == 1 { self.t[i * k + j] = 0; } else { self.t[i * k + j] &= !(near[a] | near[b]); } } } }
    }
    // keep the stars inside cx that meet every set in hs
    fn filter(&mut self, cx: u64, hs: &[u64]) {
        let k = self.k;
        if self.m == 2 {
            for i in 0..k { let a = self.vs[i] as usize; let mut v = if cx >> a & 1 == 1 { self.t[i] & cx } else { 0 }; for &h in hs { if h >> a & 1 == 0 { v &= h; } } self.t[i] = v; }
            return;
        }
        let mut b = [0u64; N]; for j in 0..k { b[j] = if cx >> self.vs[j] & 1 == 1 { cx } else { 0 }; }
        let mut q = [[0u64; N]; 32]; let nh = hs.len(); assert!(nh <= 32);
        for (e, &h) in hs.iter().enumerate() { for j in 0..k { q[e][j] = if h >> self.vs[j] & 1 == 1 { !0 } else { h }; } }
        for i in 0..k { let a = self.vs[i] as usize; let row = &mut self.t[i * k..i * k + k];
            if cx >> a & 1 == 0 { for v in row.iter_mut() { *v = 0; } continue; }
            for (v, z) in row.iter_mut().zip(&b[..k]) { *v &= *z; }
            for (e, &h) in hs.iter().enumerate() { if h >> a & 1 == 0 { for (v, z) in row.iter_mut().zip(&q[e][..k]) { *v &= *z; } } }
        }
    }
    // Pair table of x (row y = members that occur together with y; "any untouched" is written as the set rp).
    // Returns (table changed, members alive, members that are in every star).
    fn summary(&self, pt: &mut [u64; N], old: u64, unt: u64, rp: u64) -> (bool, u64, u64) {
        let k = self.k; let mut pa = [0u64; N]; let mut un = 0u64; let mut ch = false;
        for i in 0..k { let q = if self.m == 2 { self.t[i] } else { let mut z = 0; for v in &self.t[i * k..i * k + k] { z |= *v; } z }; pa[i] = q; if q != 0 { un |= bit(self.vs[i] as usize); } }
        for y in Bits(old & !un & !unt) { if pt[y] != 0 { pt[y] = 0; ch = true; } }
        for i in 0..k { let a = self.vs[i] as usize; if unt >> a & 1 == 1 || pa[i] == 0 { continue; } let q = pa[i]; let e = (q & !unt) | if q & unt != 0 { rp } else { 0 }; if pt[a] != e { pt[a] = e; ch = true; } }
        if rp != 0 {
            // a star with an untouched member contains the lowest one
            let q = match self.rank(low(rp)) { Some(i) => pa[i], None => 0 };
            for t in Bits(rp) { let e = (q & !unt) | if q & unt != 0 { rp & !bit(t) } else { 0 }; if pt[t] != e { pt[t] = e; ch = true; } }
        }
        // only members of one particular star can be in all of them
        let mut ic = 0u64;
        if un != 0 {
            let i = (0..k).find(|&i| pa[i] != 0).unwrap(); let a = self.vs[i] as usize; let b = low(pa[i]);
            let mut one = bit(a) | bit(b); if self.m == 3 { let j = self.rank(b).unwrap(); one |= bit(low(self.t[i * k + j])); }
            for y in Bits(one) {
                let by = bit(y);
                let other = (0..k).any(|i| self.vs[i] as usize != y && if self.m == 2 { self.t[i] & !by != 0 } else { (0..k).any(|j| self.vs[j] as usize != y && self.t[i * k + j] & !by != 0) });
                if !other { ic |= by; }
            }
        }
        (ch, un, ic)
    }
}
#[derive(Clone)]
struct Lists { known: u64, unt: u64, adj: [u64; N], tab: Vec<Tab>, pt: Vec<[u64; N]> }
impl Lists {
    fn new() -> Lists { Lists { known: 0, unt: 0, adj: [0; N], tab: vec![Tab::default(); N], pt: vec![[0; N]; N] } }
    fn copy_from(&mut self, o: &Lists) { self.known = o.known; self.unt = o.unt; self.adj = o.adj; for x in Bits(o.known) { let (a, b) = (&mut self.tab[x], &o.tab[x]); a.m = b.m; a.k = b.k; a.vs = b.vs; a.t.clone_from(&b.t); } }
    fn reset(&mut self, s: &St, unt: u64) { self.known = 0; self.unt = unt; self.adj = s.adj; }
}

// does star set s (canonical form) agree with the hidden truth at x?
fn matches_truth(s: &St, unt: u64, x: usize, st: u64) -> bool {
    let t = s.truth.as_ref().unwrap(); let want = t[x] & !s.adj[x];
    want & !unt == st & !unt && pc(want & unt) == pc(st & unt)
}
fn check_tab(s: &St, unt: u64, x: usize, t: &Tab, what: &str) {
    if let Some(h) = &s.truth { let want = h[x] & !s.adj[x]; let q = (want & !unt) | low_n(unt, pc(want & unt) as usize); if !t.has(q) { panic!("TESTFAIL true star of {} missing after {}", x, what); } }
}
// would a common new neighbour of y and z close a cycle that is too short?
#[inline(always)]
fn cyc(c: &Cfg, s: &St, w: &Work, y: usize, z: usize) -> bool {
    match c.girth { 3 => false, 4 => s.adj[y] >> z & 1 == 1, 5 => w.b2[y] >> z & 1 == 1, _ => w.b3[y] >> z & 1 == 1 }
}
// table of x from scratch: pairs by cycle length and sum of single increments, triples whose pairs are all possible
fn build(c: &Cfg, s: &St, w: &mut Work, x: usize, unt: u64) {
    let m = c.d - s.deg[x] as usize; let us = low_n(s.cand[x] & unt, m); let mem = (s.cand[x] & !unt) | us;
    let mut tb = std::mem::take(&mut w.ls.tab[x]); tb.set_ranks(m, mem); let k = tb.k; let mut row = [0u64; N];
    for i in 0..k { let y = tb.vs[i] as usize; for j in 0..i { let z = tb.vs[j] as usize;
        if !cyc(c, s, w, y, z) && V2::ld(&w.r).add(V2::ld(&w.inc[w.idx[x][y] as usize])).add(V2::ld(&w.inc[w.idx[x][z] as usize])).over(c.f) == 0 { row[i] |= bit(z); row[j] |= bit(y); }
    } }
    let canon = |q: u64| q & us == low_n(us, pc(q & us) as usize);
    if m == 2 { for i in 0..k { let a = bit(tb.vs[i] as usize); let mut v = row[i]; if us != 0 { for b in Bits(row[i]) { if !canon(a | bit(b)) { v &= !bit(b); } } } tb.t[i] = v; } }
    else { for i in 0..k { let a = tb.vs[i] as usize; for j in 0..k { let b = tb.vs[j] as usize; if row[i] >> b & 1 == 0 { continue; }
        let mut v = row[i] & row[j]; if us != 0 { for e in Bits(v) { if !canon(bit(a) | bit(b) | bit(e)) { v &= !bit(e); } } } tb.t[i * k + j] = v; } } }
    if c.fault == 4 { if let Some(&q) = tb.list().last() { if tb.count() > 3 { drop_star(&mut tb, q); } } }
    check_tab(s, unt, x, &tb, "making the table");
    w.ls.tab[x] = tb; w.ls.known |= bit(x);
}
fn drop_star(tb: &mut Tab, q: u64) {
    let v: Vec<usize> = Bits(q).collect(); let r: Vec<usize> = v.iter().map(|&y| tb.rank(y).unwrap()).collect(); let k = tb.k;
    if tb.m == 2 { tb.t[r[0]] &= !bit(v[1]); tb.t[r[1]] &= !bit(v[0]); }
    else { for (i, j, l) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] { tb.t[r[i] * k + r[j]] &= !bit(v[l]); tb.t[r[j] * k + r[i]] &= !bit(v[l]); } }
}
// exact test of every star of x; true if one was removed
fn exact(c: &Cfg, w: &mut Work, x: usize, pb: bool) -> bool {
    { let mut b = [0u8; N]; V2::ld(&w.r).add(V2::ld(&w.dsum)).sub(V2::ld(&w.dx[x])).st(&mut b); w.bv = b; }
    let mut tb = std::mem::take(&mut w.ls.tab[x]); let k = tb.k; let vs = tb.vs; let mut rk = [0u8; N]; for i in 0..k { rk[vs[i] as usize] = i as u8; } let mut gone = false;
    let harsh = |w: &Work, m: u32| c.fault == 5 && w.r[x] as u32 + m > c.f as u32; // deliberate fault: one unit too much per new edge
    if c.slow {
        for q in tb.list() { let mut ys = [0u8; 3]; let mut j = 0; for y in Bits(q) { ys[j] = y as u8; j += 1; } if !w.slow_star(c, x, &ys[..j], pb) { drop_star(&mut tb, q); gone = true; } }
    } else if tb.m == 2 {
        for i in 0..k { let a = vs[i] as usize; for b in Bits(tb.t[i] & above(a)) {
            if w.pair(c, x, a, b, 0, pb) && !harsh(w, 2) { continue; }
            tb.t[i] &= !bit(b); tb.t[rk[b] as usize] &= !bit(a); gone = true;
        } }
    } else {
        let mut ok = [0u64; N];
        for i in 0..k { let a = vs[i] as usize; for j in i + 1..k { let b = vs[j] as usize; if tb.t[i * k + j] != 0 && w.pair(c, x, a, b, i * k + j, pb) { ok[i] |= bit(b); ok[j] |= bit(a); } } }
        for i in 0..k { let a = vs[i] as usize; for j in i + 1..k { let b = vs[j] as usize; let q = tb.t[i * k + j] & above(b); if q == 0 { continue; }
            let good = if ok[i] >> b & 1 == 1 { ok[i] & ok[j] } else { 0 };
            for e in Bits(q) { let l = rk[e] as usize;
                if good >> e & 1 == 1 && w.triple(c, x, a, b, e, i * k + j, i * k + l, j * k + l, pb) && !harsh(w, 3) { continue; }
                tb.t[i * k + j] &= !bit(e); tb.t[j * k + i] &= !bit(e); tb.t[i * k + l] &= !bit(b); tb.t[l * k + i] &= !bit(b); tb.t[j * k + l] &= !bit(a); tb.t[l * k + j] &= !bit(a); gone = true;
            }
        } }
    }
    w.ls.tab[x] = tb; gone
}

fn close(c: &Cfg, s: &mut St, w: &mut Work, mut src: Option<&Lists>) -> V {
    w.closures += 1;
    let n = c.n; let d = c.d; let limit = if src.is_some() { c.exact.min(c.xkid) } else { c.exact };
    let pb = c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32; // otherwise the bound on r implies the one on pentagons
    'edges: loop {
        // ---- the present graph: exact r, cycles
        w.load(c, s); w.passes += 1; let mut t3 = [0u64; N]; w.eval(c, &mut t3);
        w.b2 = w.t2; w.b3 = t3; w.r = w.tr;
        if V2::ld(&w.r).over(c.f) != 0 { dead!(s, w, 0, "r too large"); }
        if c.girth >= 5 { for v in 0..n { if pc(w.b2[v]) as i32 != 1 + s.deg[v] as i32 + w.ts[v] - (c.quad >> v & 1) as i32 { dead!(s, w, 1, "short cycle"); } } }
        if c.girth == 4 { for v in 0..n { for a in Bits(s.adj[v]) { if s.adj[a] & s.adj[v] != 0 { dead!(s, w, 1, "triangle"); } } } }
        if c.qm > 0 && quads_close(&s.adj[..n], c.qm) { dead!(s, w, 1, "4-cycles too close"); }
        w.base(c); if c.dd { for v in w.dx.iter_mut() { *v = [0; N]; } w.dsum = [0; N]; } if c.dd2 { for v in w.dr.iter_mut() { *v = [0; N]; } } w.bv = w.r;
        if c.girth >= 6 { for v in 0..n { if w.pent(v) > 0 { dead!(s, w, 1, "pentagon"); } } }
        if c.kmax < 255 { for v in 0..n { if w.p[v] > c.kmax { dead!(s, w, 1, "too many pentagons"); } } }
        if !c.forb.is_empty() { for v in 0..n { if w.p[v] == c.kmax && c.forb.contains(&shape(&s.adj[..n], v)) { dead!(s, w, 7, "earlier shape"); } } }
        let mut unsat = 0u64; let mut unt = 0u64;
        for v in 0..n { if (s.deg[v] as usize) < d { unsat |= bit(v); } if s.deg[v] == 0 { unt |= bit(v); } }
        if unsat == 0 { return V::Solved; }
        let nunt = pc(unt); let t0 = if unt != 0 { low(unt) } else { Z };
        let touched = unsat & !unt;
        // Untouched vertices are interchangeable. Canonical stars use at most the three lowest, one more
        // stands for every other one, so the pair, support and star rules look at four of them only.
        let rp = low_n(unt, 4); let act = touched | rp;
        let hi = if rp != 0 { 63 - rp.leading_zeros() as usize } else { Z };
        // ---- single edges: short cycles, then exact r and pentagon counts
        w.inc.clear(); w.pin.clear();
        for x in Bits(touched) {
            let mut list = s.cand[x] & touched & above(x);
            if s.cand[x] & unt != 0 { list |= bit(t0); }
            for y in Bits(list) {
                let ok = match c.girth { 3 => true, 4 => s.adj[x] & s.adj[y] == 0, 5 => w.b3[x] >> y & 1 == 0, _ => w.b3[x] >> y & 1 == 0 && w.b2[x] & w.b2[y] == 0 };
                let v = if !ok { None } else if c.slow {
                    let mut t = [0u64; N]; w.attach(x, &[y as u8]); w.eval(c, &mut t); w.detach(x, &[y as u8]);
                    if V2::ld(&w.tr).over(c.f) != 0 { None } else { let mut o = [0; N]; V2::ld(&w.tr).sub(V2::ld(&w.r)).st(&mut o); Some(o) }
                } else if c.girth >= 5 { w.one5(c, x, y) } else {
                    let o = w.star_any(x, &[y as u8]); if V2::ld(&o).over(c.f) != 0 { None } else { let mut z = [0; N]; V2::ld(&o).sub(V2::ld(&w.r)).st(&mut z); Some(z) }
                };
                let q = if pb && v.is_some() { let q = w.pent_one(x, y); if V2::ld(&w.p).add(V2::ld(&q)).over(c.kmax) != 0 { None } else { Some(q) } } else { None };
                match v {
                    Some(v) if !pb || q.is_some() => {
                        let k = w.inc.len() as u16; w.inc.push(v); if pb { w.pin.push(q.unwrap()); } w.idx[x][y] = k; w.idx[y][x] = k;
                        // the next two untouched vertices: the same with the names exchanged
                        if y == t0 { for t in Bits(low_n(unt, 3) & !bit(t0)) { let k = w.inc.len() as u16; let mut v2 = v; v2.swap(t0, t); w.inc.push(v2); if pb { let mut q2 = q.unwrap(); q2.swap(t0, t); w.pin.push(q2); } w.idx[x][t] = k; } }
                    }
                    _ => if y == t0 { for t in Bits(unt) { s.drop_c(x, t); } } else { s.drop_c(x, y); }
                }
            }
        }
        // ---- degree rule
        let mut forced = false; let mut wl: Option<(usize, u64)> = None; let mut wp = (i64::MIN, 0u64);
        for x in Bits(unsat) {
            let m = d as u32 - s.deg[x] as u32; if m == 0 { continue; }
            let k = pc(s.cand[x]); let kt = pc(s.cand[x] & !unt);
            if k < m { dead!(s, w, 2, "too few candidates"); }
            if k == m { for y in Bits(s.cand[x]) { if s.cand[x] >> y & 1 == 1 { s.link(d, x, y); } } if (s.deg[x] as usize) < d { dead!(s, w, 2, "forced edge impossible"); } forced = true; }
            else if kt < m && touched >> x & 1 == 1 { wl = Some((x, low_n(unt, (m - kt) as usize))); } // at least m-kt untouched neighbours
        }
        if forced { continue 'edges; }
        if let Some((x, q)) = wl { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
        // ---- star tables for this state: from the earlier state where possible, otherwise new
        {
            let from = src.take(); let (okn, ount, oadj) = match from { Some(o) => (o.known, o.unt, o.adj), None => (w.ls.known, w.ls.unt, w.ls.adj) };
            let fresh = ount & !unt; w.ls.known = 0;
            let mut near = [0u64; N]; for y in 0..n { near[y] = match c.girth { 3 => 0, 4 => s.adj[y], 5 => w.b2[y], _ => w.b3[y] }; }
            for x in Bits(touched) {
                let m = d - s.deg[x] as usize; let ln = s.adj[x] & !oadj[x];
                if okn >> x & 1 == 1 {
                    let own; let old: &Tab = match from { Some(o) => &o.tab[x], None => { own = std::mem::take(&mut w.ls.tab[x]); &own } };
                    if fresh == 0 || !(0..old.k).any(|i| ount >> old.vs[i] & 1 == 1) {
                        let mut tb = std::mem::take(&mut w.ls.tab[x]);
                        let r = tb.inherit(old, m, s.cand[x], ln); if m >= 2 && r.is_some() { tb.apart(&near); } w.ls.tab[x] = tb;
                        match r {
                            None => dead!(s, w, 4, "new edge in no star"),
                            Some(al) => if m == 1 {
                                for y in Bits(s.cand[x] & touched & !al) { s.drop_c(x, y); }
                                if s.cand[x] & unt != 0 && al & unt == 0 { for t in Bits(s.cand[x] & unt) { s.drop_c(x, t); } }
                            } else { check_tab(s, unt, x, &w.ls.tab[x], "inheritance"); w.ls.known |= bit(x); }
                        }
                        continue;
                    }
                }
                if m >= 2 { build(c, s, w, x, unt); }
            }
            w.ls.unt = unt; w.ls.adj = s.adj;
        }
        for x in Bits(w.ls.known) { let mut p = w.ls.pt[x]; w.ls.tab[x].summary(&mut p, !0 & c.all, unt, rp); w.ls.pt[x] = p; }
        // an untouched vertex as the middle of a path: exact for touched ends, other untouched ends assumed possible
        if t0 < Z {
            let cx = s.cand[t0] & touched; let l: Vec<usize> = Bits(cx).collect(); let mut row = [0u64; N];
            for i in 0..l.len() { for j in 0..i { if !cyc(c, s, w, l[i], l[j]) && w.pair(c, t0, l[i], l[j], 0, pb) { row[l[i]] |= bit(l[j]); row[l[j]] |= bit(l[i]); } } }
            for u in Bits(rp) { for &y in &l { w.ls.pt[u][y] = row[y] | (rp & !bit(u)); } for t in Bits(rp & !bit(u)) { w.ls.pt[u][t] = cx | (rp & !bit(u) & !bit(t)); } }
        }
        // ---- fixpoint: supports of uncovered pairs <-> star tables (the graph does not change in here).
        // Vertices are handled one after the other, each with the latest candidates, pair tables and demands.
        // vertices u whose supports are examined; one untouched vertex outside every canonical star stands for all
        let look_u = c.all & !unt | if nunt > 4 { bit(hi) } else { rp };
        for v in w.dem.iter_mut() { v.clear(); } // demands stay valid as long as the graph does not change
        w.acc = [!0; N]; // acc[x]: vertices whose candidates or pair table changed since the rows rs[x][..] were computed
        let mut fd = !0u64; // the same for far[..]
        let mut full = touched; // vertices whose stars must be looked at again in any case
        let mut untested = touched; // vertices whose stars still need the exact test for this graph
        let mask = c.all & !unt | if t0 < Z { bit(t0) } else { 0 };
        loop {
            w.inner += 1; let mut again = false; let mut seen = 0u64;
            let mut wlog: Option<(usize, u64)> = None; let mut forced: Vec<(usize, usize)> = vec![];
            // far[t]: ends of paths t-u or t-m-u with t-u, t-m new
            for t in Bits(act) {
                let ct = s.cand[t] & act; if fd & (ct | bit(t)) == 0 { continue; }
                let mut q = ct;
                for m in Bits(ct) { q |= s.adj[m]; if (s.deg[m] as usize) + 1 < d && c.fault != 2 { q |= w.ls.pt[m][t] & s.cand[m]; } }
                w.far[t] = q;
            }
            fd = 0;
            let hot = mask & if w.hot < n { bit(w.hot) } else { 0 }; // the vertex that killed the last state goes first
            for x in Bits(hot).chain(Bits(mask & !hot)) {
                let bx = bit(x); seen |= bx; w.hs.clear();
                // ---- every uncovered pair x,u needs a supporting path of length <=3
                let un = look_u & !w.b3[x] & !bx;
                if un != 0 {
                    // over present neighbours t of x, never returning to x: one, twice = u served by >=1, >=2 of them
                    let (mut one, mut twice) = (0u64, 0u64);
                    for t in Bits(s.adj[x]) { let mut q = if act >> t & 1 == 1 { w.far[t] } else { 0 }; for m in Bits(s.adj[t] & !bx) { q |= s.cand[m]; } twice |= one & q; one |= q; }
                    let u0 = un & !one; let u1 = un & one & !twice;
                    if u0 | u1 != 0 {
                        // over new neighbours t of x: rs[x][t] = everything t would bring within reach
                        let mut any = 0u64; let ac = w.acc[x]; w.acc[x] = 0; let mut col = [0u64; N];
                        for t in Bits(s.cand[x] & act) {
                            let two = (s.deg[t] as usize) + 1 < d; let p = if two { w.ls.pt[t][x] & s.cand[t] } else { 0 };
                            if ac & (bit(t) | s.adj[t] | p) != 0 {
                                let mut q = bit(t) | w.b2[t] | p; for m in Bits(s.adj[t]) { q |= s.cand[m]; }
                                for m in Bits(p) { q |= s.adj[m]; if (s.deg[m] as usize) + 1 < d { q |= w.ls.pt[m][t] & s.cand[m]; } }
                                w.rs[x][t] = q;
                            }
                            let q = w.rs[x][t]; any |= q; for u in Bits(q & u0) { col[u] |= bit(t); }
                        }
                        if u0 & !any != 0 { w.hot = x; dead!(s, w, 3, "pair without support"); }
                        if touched & bx != 0 { for u in Bits(u0) { w.hs.push(col[u]); } } // the star of x must meet col[u]
                        for u in Bits(u1 & !any) {
                            // exactly one present neighbour sv can serve u, no new one can: pass the demand on to sv
                            let (au, cu) = (s.adj[u], s.cand[u] & act);
                            let sv = match Bits(s.adj[x]).find(|&t| { let mut q = if act >> t & 1 == 1 { w.far[t] } else { 0 }; for m in Bits(s.adj[t] & !bx) { q |= s.cand[m]; } q >> u & 1 == 1 }) { Some(t) => t, None => unreachable!() };
                            let ga = s.adj[sv] & !bx & cu;
                            if ga & ga.wrapping_sub(1) != 0 { continue; }
                            let mut gc = 0u64;
                            for z in Bits(s.cand[sv] & act) { if z == u || au >> z & 1 == 1 || (cu >> z & 1 == 1 && (s.deg[z] as usize) + 1 < d && w.ls.pt[z][sv] >> u & 1 == 1) { gc |= bit(z); } }
                            if ga == 0 {
                                if gc == 0 { w.hot = x; dead!(s, w, 3, "pair without support (2)"); }
                                let dm = &mut w.dem[sv];
                                if !dm.iter().any(|&h| h & !gc == 0) { dm.retain(|&h| gc & !h != 0); dm.push(gc); if seen >> sv & 1 == 1 { again = true; } }
                            } else if gc == 0 { forced.push((low(ga), u)); }
                        }
                    }
                }
                if touched & bx == 0 { continue; }
                // ---- the stars of x must meet all sets in hs and dem[x]; keep the minimal sets only
                w.hs.extend_from_slice(&w.dem[x]);
                if c.fault == 7 && un == 0 { let h = &w.oh[x]; w.hs.extend_from_slice(h); } // (fault 7: a mistake I really made once, demands left over from another state)
                w.hs.sort_unstable_by_key(|h| ((pc(*h) as u64) << 58) ^ (*h & (u64::MAX >> 6)));
                { let h = &mut w.hs; let mut k = 0; for i in 0..h.len() { let q = h[i]; if !h[..k].iter().any(|&g| g & !q == 0) { h[k] = q; k += 1; } } h.truncate(k.min(32)); }
                let m = d - s.deg[x] as usize; let cx = s.cand[x]; let mut chg = 0u64;
                if full & bx == 0 && cx == w.ocx[x] && w.hs == w.oh[x] { continue; }
                full &= !bx;
                let (un, ic) = if m == 1 {
                    let mut al = (cx & touched) | if cx & unt != 0 { bit(t0) } else { 0 }; for &h in &w.hs { al &= h; }
                    (al, if al & al.wrapping_sub(1) == 0 { al } else { 0 })
                } else {
                    let mut tb = std::mem::take(&mut w.ls.tab[x]); tb.filter(cx, &w.hs);
                    check_tab(s, unt, x, &tb, "demands");
                    let mut p = w.ls.pt[x]; let (ch, un, ic) = tb.summary(&mut p, c.all, unt, rp); w.ls.pt[x] = p; w.ls.tab[x] = tb;
                    if ch { chg |= bx; }
                    (un, ic)
                };
                if un == 0 { w.hot = x; dead!(s, w, 4, "no admissible star"); }
                // candidates in no star go, edges in every star are forced
                for y in Bits(cx & !un & !unt) { s.drop_c(x, y); chg |= bx | bit(y); }
                if cx & unt != 0 && un & unt == 0 { for t in Bits(cx & unt) { s.drop_c(x, t); } chg |= bx | rp; }
                for y in Bits(ic & !unt) { forced.push((x, y)); }
                if ic & unt != 0 { wlog = Some((x, ic & unt)); } // k untouched ones in every star: take the k lowest
                w.ocx[x] = s.cand[x]; { let (a, b) = (&mut w.oh[x], &w.hs); a.clear(); a.extend_from_slice(b); }
                if chg != 0 { again = true; fd |= chg; for v in w.acc.iter_mut() { *v |= chg; } }
            }
            if !forced.is_empty() {
                for (a, b) in forced { if s.adj[a] >> b & 1 == 1 { continue; } if s.cand[a] >> b & 1 == 0 { dead!(s, w, 5, "forced edge impossible"); } s.link(d, a, b); }
                continue 'edges;
            }
            if let Some((x, q)) = wlog { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
            for x in Bits(unt) { if (pc(s.cand[x]) as usize) < d { dead!(s, w, 2, "too few candidates"); } }
            if again { continue; }
            // ---- nothing left for the bit rules: test the stars exactly, smallest tables first, and return to the
            // bit rules as soon as something changed. Tables above the limit are left as they are (always safe).
            let mut ord: Vec<(usize, usize)> = Bits(untested & w.ls.known).map(|x| (w.ls.tab[x].count(), x)).collect(); ord.sort_unstable();
            let mut spent = 0;
            for (len, x) in ord {
                if len > limit { break; }
                if again && spent > c.batch { break; }
                untested &= !bit(x); spent += len;
                if exact(c, w, x, pb) { again = true; full |= bit(x); check_tab(s, unt, x, &w.ls.tab[x], "exact test"); }
            }
            if !again {
                if !c.dd || c.girth < 5 { return V::Open; }
                w.dcnt[0] += 1; let mut sum = V2::ld(&w.r); let mut grown = false; w.drch = false; let mut ds = V2::ld(&[0u8; N]);
                for x in Bits(touched) { let q = w.min_waste(c, s, x, unt); if q != w.dx[x] { grown = true; w.dx[x] = q; } ds = ds.add(V2::ld(&q)); sum = sum.add(V2::ld(&q)); }
                if !grown && !w.drch { return V::Open; }
                let mut o = [0; N]; ds.st(&mut o); w.dsum = o;
                if sum.over(c.f) != 0 { w.dcnt[1] += 1; dead!(s, w, 6, "sum of smallest wastes"); }
                let mut chg = 0u64;
                for x in Bits(touched) {
                    let bx = sum.sub(V2::ld(&w.dx[x])); let mut list = s.cand[x] & touched & above(x); if s.cand[x] & unt != 0 { list |= bit(t0); }
                    for y in Bits(list) { if bx.add(V2::ld(&w.inc[w.idx[x][y] as usize])).sub(V2::ld(&w.dx[y])).add(V2::ld(&w.dr[x * N + y])).add(V2::ld(&w.dr[y * N + x])).over(c.f) != 0 {
                        w.dcnt[2] += 1; chg |= bit(x) | bit(y); if y == t0 { for t in Bits(unt) { s.drop_c(x, t); } chg |= rp; } else { s.drop_c(x, y); }
                    } }
                }
                untested = touched; w.dcnt[3] += 1;
                if chg != 0 { full |= chg & touched; fd |= chg; for v in w.acc.iter_mut() { *v |= chg; } }
            }
        }
    }
}

// ================= fast closure for girth >= 5 (also with one given 4-cycle whose vertices are saturated) =================
// The same rules as `close`, computed on whole tables with 512-bit vectors, plus the rule of the summed wastes (see notes).
// Rows and lanes are vertices: lane masks are vertex sets. Unsaturated vertices should have the lowest numbers (`arrange`), then only
// the first L blocks of 8 lanes are used; L is a compile-time constant of the closure, chosen at run time.
#[repr(C, align(64))] #[derive(Clone, Copy)] struct Y([u8; N]);
#[repr(C, align(64))] #[derive(Clone, Copy)] struct Z8([u64; 8]);
const Y0: Y = Y([0; N]); const Z0: Z8 = Z8([0; 8]);
const S: usize = 7; // blocks per row, enough for n <= 56
type Row = [Z8; S]; const R0: Row = [Z0; S];
type B = __m512i;
#[inline(always)] fn ld(p: &Y) -> B { unsafe { _mm512_load_si512(p.0.as_ptr() as *const _) } }
#[inline(always)] fn st(p: &mut Y, v: B) { unsafe { _mm512_store_si512(p.0.as_mut_ptr() as *mut _, v) } }
#[inline(always)] fn ad(a: B, b: B) -> B { unsafe { _mm512_add_epi8(a, b) } }
#[inline(always)] fn sb(a: B, b: B) -> B { unsafe { _mm512_sub_epi8(a, b) } }
#[inline(always)] fn over(a: B, l: B) -> u64 { unsafe { _mm512_cmpgt_epu8_mask(a, l) } }
#[inline(always)] fn all8(x: u8) -> B { unsafe { _mm512_set1_epi8(x as i8) } }
#[inline(always)] fn zer() -> B { unsafe { _mm512_setzero_si512() } }
#[inline(always)] fn ones(m: u64) -> B { unsafe { _mm512_maskz_set1_epi8(m, 1) } }
#[inline(always)] fn plus1(v: B, m: u64) -> B { unsafe { _mm512_mask_sub_epi8(v, m, v, _mm512_set1_epi8(-1)) } }
#[inline(always)] fn less1(v: B, m: u64) -> B { unsafe { _mm512_mask_add_epi8(v, m, v, _mm512_set1_epi8(-1)) } }
#[inline(always)] fn only(v: B, m: u64) -> B { unsafe { _mm512_maskz_mov_epi8(m, v) } }
#[inline(always)] fn addm(v: B, m: u64, o: B) -> B { unsafe { _mm512_mask_add_epi8(v, m, v, o) } }
#[inline(always)] fn setb(v: B, m: u64, x: u8) -> B { unsafe { _mm512_mask_set1_epi8(v, m, x as i8) } }
#[inline(always)] fn mn8(a: B, b: B) -> B { unsafe { _mm512_min_epu8(a, b) } }
#[inline(always)] fn mx8(a: B, b: B) -> B { unsafe { _mm512_max_epu8(a, b) } }
#[inline(always)] fn lw(p: &Z8) -> B { unsafe { _mm512_load_si512(p.0.as_ptr() as *const _) } }
#[inline(always)] fn sw(p: &mut Z8, v: B) { unsafe { _mm512_store_si512(p.0.as_mut_ptr() as *mut _, v) } }
#[inline(always)] fn all64(x: u64) -> B { unsafe { _mm512_set1_epi64(x as i64) } }
#[inline(always)] fn and(a: B, b: B) -> B { unsafe { _mm512_and_si512(a, b) } }
#[inline(always)] fn or(a: B, b: B) -> B { unsafe { _mm512_or_si512(a, b) } }
#[inline(always)] fn mk(m: u64, j: usize) -> u8 { (m >> (8 * j)) as u8 }
#[inline(always)] fn nz(a: B, j: usize) -> u64 { unsafe { (_mm512_test_epi64_mask(a, a) as u64) << (8 * j) } } // lanes that are not empty, as vertices
#[inline(always)] fn lanes_of(r: &Row, u: u64, a: u64, l: usize) -> u64 { let q = all64(u); let mut h = 0u64; for j in 0..l { h |= (unsafe { _mm512_mask_test_epi64_mask(mk(a, j), lw(&r[j]), q) } as u64) << (8 * j); } h }

// All admissible stars of one vertex. m=3: z[a][b] = set of third members for a,b (rows of living members only are meaningful),
// pa[a] = union of row a = partners of a; m=2: pa[a] = partners of a is the whole table. al = members that occur in some star.
struct Tb { m: usize, al: u64, pa: Row, z: Box<[Row; 8 * S]> }
impl Default for Tb { fn default() -> Tb { Tb { m: 0, al: 0, pa: R0, z: vec![R0; 8 * S].into_boxed_slice().try_into().ok().unwrap() } } }
impl Tb {
    #[inline(always)] fn w(&self, a: usize, b: usize) -> u64 { self.z[a][b / 8].0[b & 7] }
    #[inline(always)] fn wm(&mut self, a: usize, b: usize) -> &mut u64 { &mut self.z[a][b / 8].0[b & 7] }
    #[inline(always)] fn p(&self, a: usize) -> u64 { self.pa[a / 8].0[a & 7] }
    #[inline(always)] fn pm(&mut self, a: usize) -> &mut u64 { &mut self.pa[a / 8].0[a & 7] }
    fn copy(&mut self, o: &Tb, l: usize) { self.m = o.m; self.al = o.al; self.pa = o.pa; if o.m == 3 { for a in Bits(o.al) { for j in 0..l { self.z[a][j] = o.z[a][j]; } } } }
    // The table of an earlier graph for a later one: cx = candidates now, ln = neighbours gained since, near[y] = vertices that must not
    // go together with y (nr = the complements as a row). None: the new neighbours were in no star together. m=1: the allowed set.
    // t and o may be the same table: raw pointers, and everything is read before it is overwritten.
    #[inline(always)]
    // [3.7, 3.12]
    unsafe fn inherit<const L: usize>(t: *mut Tb, o: *const Tb, m: usize, cx: u64, ln: u64, near: &[u64; N], nr: &Row) -> Option<u64> { unsafe {
        let (om, oal) = ((*o).m, (*o).al); let (op, oz) = (std::ptr::addr_of!((*o).pa) as *const __m512i, (*o).z.as_ptr() as *const __m512i); let (tp, tz) = (std::ptr::addr_of_mut!((*t).pa) as *mut __m512i, (*t).z.as_mut_ptr() as *mut __m512i);
        if ln & !oal != 0 { return None; }
        if m == 1 { let a = low(ln); return Some(cx & if om == 2 { *(op as *const u64).add(a) } else { *(oz as *const u64).add(a * 8 * S + low(ln & (ln - 1))) }); }
        let cx = cx & oal; (*t).m = m; let cv = all64(cx); let mut al = 0u64; // lanes of vertices that were not members then hold old rubbish
        if m == 2 { let r = if om == 2 { op } else { oz.add(low(ln) * S) }; for j in 0..L { let v = _mm512_maskz_and_epi64(mk(cx, j), and(_mm512_load_si512(r.add(j)), lw(&nr[j])), cv); al |= nz(v, j); _mm512_store_si512(tp.add(j), v); } }
        else {
            let mut ac = [zer(); L];
            for a in Bits(cx) { let na = !near[a] & cx; let nv = all64(na); let (r, q) = (oz.add(a * S), tz.add(a * S)); for j in 0..L { let v = _mm512_maskz_and_epi64(mk(na, j), and(_mm512_load_si512(r.add(j)), lw(&nr[j])), nv); ac[j] = or(ac[j], v); _mm512_store_si512(q.add(j), v); } }
            for j in 0..L { al |= nz(ac[j], j); _mm512_store_si512(tp.add(j), ac[j]); }
        }
        (*t).al = al; Some(0)
    } }
    // stars outside cx go
    #[inline(always)]
    // [3.12]
    fn within<const L: usize>(&mut self, cx: u64) {
        let cv = all64(cx); if self.m == 2 { let mut al = 0; for j in 0..L { let v = unsafe { _mm512_maskz_and_epi64(mk(cx, j), lw(&self.pa[j]), cv) }; al |= nz(v, j); sw(&mut self.pa[j], v); } self.al = al; return; }
        self.al &= cx; for a in Bits(self.al) { for j in 0..L { let q = &mut self.z[a & 63][j]; let v = unsafe { _mm512_maskz_and_epi64(mk(cx, j), lw(q), cv) }; sw(q, v); } } self.unite::<L>();
    }
    // Every star must meet h; true if a star was removed (pa and al are then up to date again)
    #[inline(always)]
    // [3.10]
    fn meet<const L: usize>(&mut self, h: u64) -> bool {
        let o = self.al & !h; if (pc(o) as usize) < self.m { return false; }
        let ov = all64(o); let mut any = 0u8; for j in 0..L { any |= unsafe { _mm512_mask_test_epi64_mask(mk(o, j), lw(&self.pa[j]), ov) }; }
        if any == 0 { return false; } // no two members outside h go together
        let hv = all64(h);
        if self.m == 2 { let mut al = 0; for j in 0..L { let v = lw(&self.pa[j]); let v = unsafe { _mm512_mask_and_epi64(v, mk(o, j), v, hv) }; al |= nz(v, j); sw(&mut self.pa[j], v); } self.al = al; return true; }
        let mut gone = 0u8; for a in Bits(o) { for j in 0..L { let q = &mut self.z[a & 63][j]; let k = mk(o, j); let v = lw(q); unsafe { gone |= _mm512_mask_test_epi64_mask(k, v, ov); sw(q, _mm512_mask_and_epi64(v, k, v, hv)); } } }
        if gone != 0 { self.unite::<L>(); } gone != 0
    }
    // partner sets and living members (m=3)
    #[inline(always)]
    fn unite<const L: usize>(&mut self) { let mut ac = [zer(); L]; for a in Bits(self.al) { for j in 0..L { ac[j] = or(ac[j], lw(&self.z[a & 63][j])); } } let mut al = 0; for j in 0..L { al |= nz(ac[j], j); sw(&mut self.pa[j], ac[j]); } self.al = al; }
    fn count(&self, l: usize) -> usize { let mut z = zer(); if self.m == 2 { for j in 0..l { z = unsafe { _mm512_mask_add_epi64(z, mk(self.al, j), z, _mm512_popcnt_epi64(lw(&self.pa[j]))) }; } } else { for a in Bits(self.al) { for j in 0..l { z = unsafe { _mm512_mask_add_epi64(z, mk(self.al, j), z, _mm512_popcnt_epi64(lw(&self.z[a & 63][j]))) }; } } } (unsafe { _mm512_reduce_add_epi64(z) }) as usize / if self.m == 2 { 2 } else { 6 } }
    fn has(&self, q: u64) -> bool { if q & !self.al != 0 || pc(q) as usize != self.m { return false; } let v: Vec<usize> = Bits(q).collect(); if self.m == 2 { self.p(v[0]) >> v[1] & 1 == 1 } else { self.w(v[0], v[1]) >> v[2] & 1 == 1 } }
    fn list(&self) -> Vec<u64> { let mut l = vec![]; for a in Bits(self.al) { for b in Bits(self.p(a) & above(a)) { if self.m == 2 { l.push(bit(a) | bit(b)); } else { for e in Bits(self.w(a, b) & above(b)) { l.push(bit(a) | bit(b) | bit(e)); } } } } l }
    // take one star out; `tidy` afterwards
    // [4.4]
    fn drop_star(&mut self, q: u64) { let v: Vec<usize> = Bits(q).collect(); if self.m == 2 { *self.pm(v[0]) &= !bit(v[1]); *self.pm(v[1]) &= !bit(v[0]); } else { for (a, b, e) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] { *self.wm(v[a], v[b]) &= !bit(v[e]); *self.wm(v[b], v[a]) &= !bit(v[e]); } } }
    fn tidy(&mut self) { let al = self.al; let mut nal = 0; if self.m == 3 { for b in Bits(al) { let mut p = 0; for a in Bits(al & !bit(b)) { if self.w(a, b) != 0 { p |= bit(a); } } *self.pm(b) = p; } } for b in Bits(al) { if self.p(b) != 0 { nal |= bit(b); } } self.al = nal; }
    // members that are in every star (the table is not empty)
    // [3.11]
    fn common(&self, l: usize) -> u64 {
        let a = low(self.al); let b = low(self.p(a)); let mut one = bit(a) | bit(b); if self.m == 3 { one |= bit(low(self.w(a, b))); } let mut ic = 0;
        for y in Bits(one) { let ny = all64(!bit(y)); let o = self.al & !bit(y); let hit = |r: &Row| (0..l).any(|j| unsafe { _mm512_mask_test_epi64_mask(mk(o, j), lw(&r[j]), ny) } != 0);
            if !(if self.m == 2 { hit(&self.pa) } else { Bits(o).any(|a| hit(&self.z[a & 63])) }) { ic |= bit(y); } }
        ic
    }
}
// star tables of all vertices of a graph (adj), and for every vertex x the vector dx[x]: whatever star x gets, the walks that
// leave the graph through a new edge at x (from x outwards) cost at least dx[x][v] of the slack of v
struct L5 { known: u64, unt: u64, adj: [u64; N], tab: Vec<Tb>, dx: Vec<Y> }
impl L5 {
    fn new() -> L5 { L5 { known: 0, unt: 0, adj: [0; N], tab: (0..8 * S).map(|_| Tb::default()).collect(), dx: vec![Y0; N] } }
    fn copy_from(&mut self, o: &L5) { self.known = o.known; self.unt = o.unt; self.adj = o.adj; for x in Bits(o.known) { self.tab[x].copy(&o.tab[x], S); } self.dx.copy_from_slice(&o.dx); }
    fn reset(&mut self, s: &St, unt: u64) { self.known = 0; self.unt = unt; self.adj = s.adj; for v in self.dx.iter_mut() { *v = Y0; } }
}
struct K5 {
    nb: [[u8; 4]; N], deg: [u8; N], b1: [u64; N], b2: [u64; N], b3: [u64; N], s2: [u64; N], ts: [i32; N], quad: u64,
    r: Y, p: Y, ds: Y,
    d1: Vec<Y>, dir: Vec<Y>, inc: Vec<Y>, pin: Vec<Y>, ix: Vec<[u16; N]>, // d1[y][v] = |B1(y) & B3(v)|; per ordered pair x->y: waste of the walks through it; per pair: both directions together, new pentagons
    mx: Vec<Y>, mxo: [i32; N], bs: Vec<Y>, // largest totals over the stars of x at the last exact test, and the base used there
    pt: Vec<Row>, rt: Vec<Row>, gt: Vec<Row>, lr: Vec<Row>, lg: Vec<Row>, lc: [u64; N], far: [u64; N], n0: [u64; N], n1: [u64; N], n2: [u64; N],
    // only for graphs with short cycles (G): pre[x][v] = 2-walks from v to x, one less if v is at distance 2; ex[y] = walks of length <=2 from y minus |B2(y)|;
    // near[y] = vertices that must not be in a star together with y; no[x] = vertices that must not become neighbours of x; nbv, dgv = neighbours and degrees as byte vectors
    pre: Vec<Y>, ex: [i32; N], near: [u64; N], no: [u64; N], nbv: [Y; 4], dgv: Y, evals: u64,
    iv: Vec<Y>, dv: Vec<Y>, pv: Vec<Y>, // per member of the table under test
    xx: Vec<Y>, yy: Vec<Y>, t0: Vec<Y>, t1: Vec<Y>, tq: Vec<Y>, tn: Vec<u8>, trk: [u16; N], have: [u64; N], // what two new edges xa, xb cost on top of the single ones, for all x at once
    ls: L5, tmp: Tb, hot: usize, left: u64, fault: u32,
    closures: u64, passes: u64, rounds: u64, sweeps: u64, stars: u64, why: [u64; 10], tick: [u64; 4], // tick: cycles in the closures of the states themselves, of their children, in all; number of the former
}
macro_rules! dead5 { ($s:expr, $w:expr, $k:expr, $why:expr) => {{ if $s.truth.is_some() { panic!("TESTFAIL completable state declared dead (k5): {}", $why); } $w.why[$k] += 1; return V::Dead; }} }
fn check_tb(s: &St, unt: u64, x: usize, t: &Tb, what: &str) {
    if let Some(h) = &s.truth { let want = h[x] & !s.adj[x]; let q = (want & !unt) | low_n(unt, pc(want & unt) as usize); if !t.has(q) { panic!("TESTFAIL true star of {} missing after {} (k5)", x, what); } }
}
// the untouched members of a star are always the lowest untouched vertices ut: which members may still join the set q?
// [3.4]
fn next_free(ut: &[usize], us: u64, q: u64) -> u64 {
    let h = pc(q & us) as usize; let mut free = 0; let mut miss = 0; for (i, &t) in ut.iter().enumerate() { if i <= h && q >> t & 1 == 0 { free |= bit(t); miss += 1; } }
    if q & us == low_n(us, h) { !us | free } else if miss == 1 && q & us & !low_n(us, h + 1) == 0 { free } else { 0 }
}
impl K5 {
    fn new() -> K5 {
        K5 { nb: [[Z as u8; 4]; N], deg: [0; N], b1: [0; N], b2: [0; N], b3: [0; N], s2: [0; N], ts: [0; N], quad: 0, r: Y0, p: Y0, ds: Y0,
            d1: vec![Y0; N], dir: Vec::with_capacity(4096), inc: Vec::with_capacity(2048), pin: Vec::with_capacity(2048), ix: vec![[0; N]; N], mx: vec![Y0; N], mxo: [0; N], bs: vec![Y0; N],
            pt: vec![R0; N], rt: vec![R0; N], gt: vec![R0; N], lr: vec![R0; N], lg: vec![R0; N], lc: [0; N], far: [0; N], n0: [0; N], n1: [0; N], n2: [0; N], pre: vec![Y0; N], ex: [0; N], near: [0; N], no: [0; N], nbv: [Y0; 4], dgv: Y0, evals: 0, iv: vec![Y0; N], dv: vec![Y0; N], pv: vec![Y0; N], xx: vec![], yy: vec![], ls: L5::new(), t0: vec![Y0; 2048], t1: vec![Y0; 2048], tq: vec![Y0; 2048], tn: vec![0; 2048], trk: [0; N], have: [0; N], tmp: Tb::default(), hot: N, left: u64::MAX, fault: 0, closures: 0, passes: 0, rounds: 0, sweeps: 0, stars: 0, why: [0; 10], tick: [0; 4] }
    }
    // balls, r and the number of 2-walks of the present graph
    // [0, 3.1]
    fn eval(&mut self, c: &Cfg, s: &St) {
        let n = c.n; self.nb = s.nb; self.deg = s.deg; self.deg[Z] = 1; self.b1[Z] = 0; for v in 0..n { self.b1[v] = s.adj[v] | bit(v); }
        for v in 0..n { let q = self.nb[v]; let (a, b, e, g) = (q[0] as usize & 63, q[1] as usize & 63, q[2] as usize & 63, q[3] as usize & 63);
            self.b2[v] = self.b1[v] | self.b1[a] | self.b1[b] | self.b1[e] | self.b1[g]; self.ts[v] = self.deg[a] as i32 + self.deg[b] as i32 + self.deg[e] as i32 + self.deg[g] as i32 - 4; self.s2[v] = self.b2[v] & !self.b1[v]; }
        for v in n..N { self.b2[v] = 0; self.b3[v] = 0; self.s2[v] = 0; self.p.0[v] = 0; } self.ts[Z] = 0; self.r = Y0;
        for v in 0..n { let q = self.nb[v]; let (a, b, e, g) = (q[0] as usize & 63, q[1] as usize & 63, q[2] as usize & 63, q[3] as usize & 63);
            let b3 = self.b1[v] | self.b2[a] | self.b2[b] | self.b2[e] | self.b2[g]; let dg = self.deg[v] as i32;
            let w = 1 + dg + self.ts[v] + self.ts[a] + self.ts[b] + self.ts[e] + self.ts[g] - dg * (dg - 1); self.b3[v] = b3; self.r.0[v] = (w - pc(b3) as i32) as u8; }
    }
    // [3.3]
    fn pent(&self, v: usize) -> u32 { let s2 = self.s2[v]; let mut k = 0; for b in Bits(s2) { k += pc(self.b1[b] & s2) - 1; } k / 2 }
    // waste of the new walks whose first new edge is x->y: ends in B2(y) from x, in B1(y) from the neighbours of x, y itself from S2(x)
    #[inline(always)]
    // [3.5]
    fn dir1<const G: bool>(&self, x: usize, y: usize) -> B { let v = ones(self.s2[x] & self.b3[y]); let v = unsafe { _mm512_mask_mov_epi8(v, self.b1[x] & !bit(x), ld(&self.d1[y])) }; let v = if G { ad(v, ld(&self.pre[x])) } else { v }; setb(v, bit(x), (pc(self.b2[y] & self.b3[x]) as i32 + if G { self.ex[y] } else { 0 }) as u8) }
    // new pentagons through xy: x-a-z-b-y with z at distance 2 from both
    #[inline(always)]
    // [3.3, 3.6]
    fn pent1(&self, x: usize, y: usize) -> B { let mut v = zer(); for z in Bits(self.s2[x] & self.s2[y]) { v = plus1(v, (self.b1[z] & (self.b1[x] | self.b1[y])) | bit(x) | bit(y) | bit(z)); } v }
    // Two new edges xa, xb: what comes on top of the two single values, except at x itself (done with sets by the caller).
    #[inline(always)]
    // [3.6]
    fn cross(&self, x: usize, a: usize, b: usize) -> B {
        let nx = !self.b3[x]; let (na, nb) = (self.b1[a] & !bit(a), self.b1[b] & !bit(b));
        let m1 = (self.s2[a] & self.s2[b] & nx) | (na & self.b3[b]) | (nb & self.b3[a]); let m2 = ((na & self.s2[b]) | (nb & self.s2[a])) & nx;
        let v = plus1(ones(m1), m2); addm(addm(v, bit(a), ld(&self.d1[b])), bit(b), ld(&self.d1[a]))
    }
    // The same for every x: cross(x,a,b) = t0 + (t1 outside B3(x)); pent2(x,a,b) = tq, and tn at x. Computed once per graph, when first needed.
    #[inline(always)]
    // [3.6]
    fn pair(&mut self, a: usize, b: usize, pb: bool) -> usize {
        let (a, b) = if a > b { (a & 63, b & 63) } else { (b & 63, a & 63) }; let (i, j) = (self.trk[a] as usize, self.trk[b] as usize); let id = (i * (i.wrapping_sub(1)) / 2 + j) & 2047;
        if self.have[a] >> b & 1 == 0 { self.have[a] |= bit(b);
            let (na, nb) = (self.b1[a] & !bit(a), self.b1[b] & !bit(b)); let m = (na & self.b3[b]) | (nb & self.b3[a]); let q = (na & self.s2[b]) | (nb & self.s2[a]);
            let v = addm(addm(ones(m), bit(a), ld(&self.d1[b])), bit(b), ld(&self.d1[a])); st(&mut self.t0[id], v); st(&mut self.t1[id], plus1(ones(q), self.s2[a] & self.s2[b] & !m));
            if pb { let mut v = zer(); let mut k = 0; for c in Bits(nb & self.s2[a]) { k += 1; v = plus1(v, (self.b1[c] & self.b1[a]) | bit(a) | bit(b) | bit(c)); } st(&mut self.tq[id], v); self.tn[id] = if self.fault == 20 { k + 1 } else { k }; } }
        id
    }
    // new pentagons x-a-e-c-b through both new edges
    #[inline(always)]
    // [3.3, 3.6]
    fn pent2(&self, x: usize, a: usize, b: usize) -> B { let mut v = zer(); for c in Bits(self.b1[b] & !bit(b) & self.s2[a]) { v = plus1(v, (self.b1[c] & self.b1[a]) | bit(x) | bit(a) | bit(b) | bit(c)); } v }
    #[inline(always)] fn sing(&self, x: usize, y: usize) -> B { sb(ld(&self.inc[self.ix[x][y] as usize >> 1]), ld(&self.ls.dx[y])) }
    // Numbers that are trivial when the girth is at least 5. With qm >= 1 (all 4-cycles vertex-disjoint and at distance >= qm from each other) no new
    // 4-cycle may contain a vertex of t = vertices at distance < qm from a 4-cycle, and no two new ones may arise together.
    // [3.2]
    fn short_cycles(&mut self, c: &Cfg, s: &St, act: u64) {
        let n = c.n; for i in 0..4 { self.nbv[i] = Y([Z as u8; N]); for v in 0..n { self.nbv[i].0[v] = self.nb[v][i]; } } self.dgv = Y(self.deg);
        let mut t = 0u64; if c.qm > 0 { t = quads(&s.adj[..n]); for _ in 1..c.qm { let mut u = t; for v in Bits(t) { u |= s.adj[v]; } t = u; } }
        for x in 0..n { self.ex[x] = 1 + self.deg[x] as i32 + self.ts[x] - pc(self.b2[x]) as i32; self.near[x] = if c.girth >= 4 { self.b1[x] } else { bit(x) }; self.no[x] = if c.girth >= 4 { self.b2[x] } else { self.b1[x] };
            if c.qm > 0 { let ax = s.adj[x]; let (mut one, mut two, mut bad) = (0u64, 0u64, 0u64); for p in Bits(ax) { let q = s.adj[p] & !bit(x); two |= one & q; one |= q; if t >> p & 1 == 1 { bad |= q; } } // x-p-y with a new vertex joined to x and y
                self.near[x] |= if t >> x & 1 == 1 { one } else { two | bad | (one & t) };
                let (mut one, mut two, mut bad) = (0u64, 0u64, 0u64); for p in Bits(ax) { for q in Bits(s.adj[p] & !bit(x)) { let e = s.adj[q] & !bit(p); two |= one & e; one |= e; if (t >> p | t >> q) & 1 == 1 { bad |= e; } } } // x-p-q-y and the new edge xy
                self.no[x] |= if t >> x & 1 == 1 { one } else { two | bad | (one & t) }; } }
        for x in Bits(act) { let mut q = zer(); for i in 0..self.deg[x] as usize { q = plus1(q, s.adj[self.nb[x][i] as usize & 63]); } st(&mut self.pre[x], only(less1(q, self.s2[x]), !bit(x))); }
    }
    // r(v) of the present graph with the new star (x,q), from the adjacency alone, for all v at once
    #[inline(never)]
    // [3.6]
    fn whole(&mut self, x: usize, q: u64, all: u64) -> B {
        self.evals += 1; #[repr(C, align(64))] struct T([u64; N]); let mut a1 = T(self.b1); let mut nb = [self.nbv[0], self.nbv[1], self.nbv[2], self.nbv[3]]; let mut dg = self.dgv; let mut k = dg.0[x] as usize;
        a1.0[x] |= q; for y in Bits(q) { a1.0[y] |= bit(x); nb[k & 3].0[x] = y as u8; k += 1; let e = dg.0[y] as usize; nb[e & 3].0[y] = x as u8; dg.0[y] = e as u8 + 1; } dg.0[x] = k as u8;
        let mut b2 = T([0; N]); let mut cnt = Y0; let g = (64 - all.leading_zeros() as usize + 7) / 8;
        unsafe {
            let ix = |i: usize, j: usize| _mm512_cvtepu8_epi64(_mm_loadl_epi64(nb[i].0.as_ptr().add(8 * j) as *const _));
            for j in 0..g { let mut v = _mm512_load_si512(a1.0.as_ptr().add(8 * j) as *const _); for i in 0..4 { v = or(v, _mm512_i64gather_epi64::<8>(ix(i, j), a1.0.as_ptr() as *const _)); } _mm512_store_si512(b2.0.as_mut_ptr().add(8 * j) as *mut _, v); }
            for j in 0..g { let mut v = _mm512_load_si512(a1.0.as_ptr().add(8 * j) as *const _); for i in 0..4 { v = or(v, _mm512_i64gather_epi64::<8>(ix(i, j), b2.0.as_ptr() as *const _)); } _mm_storel_epi64(cnt.0.as_mut_ptr().add(8 * j) as *mut _, _mm512_cvtepi64_epi8(_mm512_popcnt_epi64(v))); }
            let d = ld(&dg); let mut ts = zer(); for i in 0..4 { ts = ad(ts, _mm512_permutexvar_epi8(ld(&nb[i]), d)); } ts = only(sb(ts, all8(4)), all); let mut t2 = zer(); for i in 0..4 { t2 = ad(t2, _mm512_permutexvar_epi8(ld(&nb[i]), ts)); }
            let sq = _mm512_shuffle_epi8(_mm512_broadcast_i32x4(_mm_setr_epi8(0, 0, 2, 6, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)), d);
            only(sb(sb(ad(ad(ad(all8(1), d), ts), t2), sq), ld(&cnt)), all)
        }
    }
    // every possible new edge between touched vertices: what it costs, in both directions; impossible ones are dropped
    #[inline(always)]
    // [3.2, 3.3, 3.5, 3.8, 3.9]
    fn pairs<const G: bool>(&mut self, c: &Cfg, s: &mut St, touched: u64, unt: u64, rb: B, pb: bool) {
        let fv = all8(c.f);
        if G { self.short_cycles(c, s, touched | low_n(unt, 4)); }
        for y in Bits(touched) { let v = all64(self.b1[y]); for j in 0..8 { unsafe { let q = _mm512_popcnt_epi64(and(v, _mm512_loadu_si512(self.b3.as_ptr().add(8 * j) as *const _))); _mm_storel_epi64(self.d1[y].0.as_mut_ptr().add(8 * j) as *mut _, _mm512_cvtepi64_epi8(q)); } } }
        for t in Bits(low_n(unt, 3)) { self.d1[t] = Y0; }
        self.have = [0; N]; for (i, y) in Bits(touched).enumerate() { self.trk[y] = i as u16; }
        self.dir.clear(); self.inc.clear(); self.pin.clear();
        for x in Bits(touched) {
            for y in Bits(s.cand[x] & touched & if G { self.no[x] } else { self.b3[x] }) { s.drop_c(x, y); }
            let bx = if c.fault == 22 { rb } else { sb(rb, ld(&self.ls.dx[x])) };
            for y in Bits(s.cand[x] & touched & above(x)) {
                if c.girth >= 6 && self.b2[x] & self.b2[y] != 0 { s.drop_c(x, y); continue; }
                let (u, v) = (self.dir1::<G>(x, y), self.dir1::<G>(y, x)); let i = ad(u, v); if over(sb(ad(bx, i), ld(&self.ls.dx[y])), fv) != 0 { s.drop_c(x, y); continue; }
                if pb { let q = self.pent1(x, y); if over(ad(ld(&self.p), q), all8(c.kmax)) != 0 { s.drop_c(x, y); continue; } let mut z = Y0; st(&mut z, q); self.pin.push(z); }
                let k = self.dir.len() as u16; let mut z = Y0; st(&mut z, i); self.inc.push(z); st(&mut z, u); self.dir.push(z); st(&mut z, v); self.dir.push(z); self.ix[x][y] = k; self.ix[y][x] = k + 1;
            }
        }
    }
    // table of x from nothing: pairs by cycle length and sums of single values, triples whose pairs are all possible
    // [3.4, 3.7, 3.8]
    fn build<const L: usize, const G: bool>(&mut self, c: &Cfg, s: &St, x: usize, unt: u64) {
        let m = c.d - s.deg[x] as usize; let us = low_n(s.cand[x] & unt, m); let mem = (s.cand[x] & !unt) | us; let fv = all8(c.f);
        let tb = unsafe { &mut *(&mut self.ls.tab[x] as *mut Tb) }; tb.m = m; let base = sb(ad(ld(&self.r), ld(&self.ds)), ld(&self.ls.dx[x])); let mut rw = R0; let mut iv = [Y0; N];
        for y in Bits(mem & !unt) { st(&mut iv[y & 63], self.sing(x, y)); } // untouched members cost nothing, or little with short cycles around
        if G { for y in Bits(us) { iv[y & 63] = self.pre[x]; iv[y & 63].0[y] = self.ex[x] as u8; } }
        for y in Bits(mem) { let near = if G { self.near[y] } else if c.girth >= 6 { self.b3[y] } else { self.b2[y] }; let bi = ad(base, ld(&iv[y & 63]));
            for z in Bits(mem & !near & (bit(y) - 1)) { if over(ad(bi, ld(&iv[z & 63])), fv) == 0 { rw[y / 8].0[y & 7] |= bit(z); rw[z / 8].0[z & 7] |= bit(y); } } }
        let ut: Vec<usize> = Bits(us).collect();
        if m == 2 { for y in Bits(mem) { rw[y / 8].0[y & 7] &= if us != 0 { next_free(&ut, us, bit(y)) } else { !0 }; } tb.pa = rw; tb.al = 0; for j in 0..L { tb.al |= nz(lw(&rw[j]), j); } }
        else {
            for a in Bits(mem) { let w = rw[a / 8].0[a & 7]; let v = all64(if us != 0 && us >> a & 1 == 0 { w & next_free(&ut, us, bit(a)) } else { w }); for j in 0..L { let q = unsafe { _mm512_maskz_and_epi64(mk(w, j), v, lw(&rw[j])) }; sw(&mut tb.z[a][j], q); }
                if us != 0 { for b in Bits(if us >> a & 1 == 1 { mem } else { us }) { *tb.wm(a, b) = if w >> b & 1 == 1 { w & rw[b / 8].0[b & 7] & next_free(&ut, us, bit(a) | bit(b)) } else { 0 }; } } }
            tb.al = mem; tb.unite::<L>();
        }
        check_tb(s, unt, x, tb, "making the table"); self.ls.known |= bit(x);
    }
    // The table of x when some untouched vertices (nt) have been touched since. The old stars are written with the lowest untouched vertices
    // o0,o1,o2 of that time, which stand for any others; now the touched ones among them are named (cz) and the rest is written with the lowest
    // untouched ones u0,u1,u2 of today. m=3 or 2, no new neighbour at x. The caller still removes what has come too close.
    // [3.12]
    fn rename<const L: usize>(tb: &mut Tb, o: &Tb, ou: u64, cx: u64, nt: u64, unt: u64, fault: u32) {
        let ov: Vec<usize> = Bits(ou).take(3).collect(); let nv: Vec<usize> = Bits(unt & cx).take(3).collect(); let cz = if fault == 14 { 0 } else { nt & cx }; let old = o.al & !ou & cx; let m = o.m; tb.m = m;
        let b0 = bit(ov[0]); let u = |k: usize| if k < nv.len() { bit(nv[k]) } else { 0 };
        if m == 2 {
            // one = partners a with {a,o0}; two = {o0,o1} possible
            let one = o.p(ov[0]) & old; let two = ov.len() > 1 && o.p(ov[0]) >> ov[1] & 1 == 1; tb.pa = R0;
            for a in Bits(old) { let q = o.p(a); *tb.pm(a) = (q & old) | if q & b0 != 0 { cz | u(0) } else { 0 }; }
            for z in Bits(cz) { *tb.pm(z) = one | if two { (cz & !bit(z)) | u(0) } else { 0 }; }
            if u(0) != 0 { *tb.pm(nv[0]) = one | if two { cz | u(1) } else { 0 }; } if u(1) != 0 && two { *tb.pm(nv[1]) = u(0); }
            tb.al = 0; for j in 0..L { tb.al |= nz(lw(&tb.pa[j]), j); } return;
        }
        let w = |a: usize, b: usize| if o.al >> a & 1 == 1 { o.w(a, b) } else { 0 };
        // for an old member a: f1(a) = members b with {a,b,o0}; f2 = members a with {a,o0,o1}; f3 = {o0,o1,o2} possible
        let f2 = if ov.len() > 1 { w(ov[0], ov[1]) & old } else { 0 }; let f3 = ov.len() > 2 && w(ov[0], ov[1]) >> ov[2] & 1 == 1;
        let mem = old | cz | u(0) | u(1) | u(2); let oldv = all64(old); let fill = all64(cz | u(0)); let bv = all64(b0);
        for a in Bits(old) {
            let mut f1 = 0u64; for j in 0..L { let q = lw(&o.z[a][j]); unsafe { let k = _mm512_mask_test_epi64_mask(mk(old, j), q, bv); f1 |= (k as u64) << (8 * j); let v = _mm512_maskz_and_epi64(mk(old, j), q, oldv); sw(&mut tb.z[a][j], _mm512_mask_or_epi64(v, k, v, fill)); } }
            let t = f2 >> a & 1 == 1; for z in Bits(cz) { *tb.wm(a, z) = f1 | if t { (cz & !bit(z)) | u(0) } else { 0 }; }
            if u(0) != 0 { *tb.wm(a, nv[0]) = f1 | if t { cz | u(1) } else { 0 }; } if u(1) != 0 { *tb.wm(a, nv[1]) = if t { u(0) } else { 0 }; } if u(2) != 0 { *tb.wm(a, nv[2]) = 0; }
        }
        for y in Bits(mem & !old) { tb.z[y] = R0; for a in Bits(old) { let v = tb.w(a, y); *tb.wm(y, a) = v; } }
        for z in Bits(cz) { for y in Bits(cz & !bit(z)) { *tb.wm(z, y) = f2 | if f3 { (cz & !bit(z) & !bit(y)) | u(0) } else { 0 }; }
            if u(0) != 0 { let v = f2 | if f3 { (cz & !bit(z)) | u(1) } else { 0 }; *tb.wm(z, nv[0]) = v; *tb.wm(nv[0], z) = v; } if u(1) != 0 && f3 { *tb.wm(z, nv[1]) = u(0); *tb.wm(nv[1], z) = u(0); } }
        if u(1) != 0 { let v = f2 | if f3 { cz | u(2) } else { 0 }; *tb.wm(nv[0], nv[1]) = v; *tb.wm(nv[1], nv[0]) = v; }
        if u(2) != 0 && f3 { for (a, b, e) in [(0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0)] { *tb.wm(nv[a], nv[b]) = u(e); } }
        tb.al = mem; tb.unite::<L>();
    }
    // Exact test of every star of x; finds the new dx[x] (smallest waste of the outgoing walks over the remaining stars). True if a star went.
    // [3.3, 3.6, 3.7, 3.8]
    fn exact<const L: usize, const G: bool>(&mut self, c: &Cfg, x: usize, unt: u64, pb: bool) -> bool {
        let tb = unsafe { &mut *(&mut self.ls.tab[x] as *mut Tb) }; let bx = bit(x); let nx = !self.b3[x]; let f = c.f as i32; let fv = all8(c.f); let kv = all8(c.kmax); let k = pc(tb.al) as usize;
        let b0 = sb(ad(ld(&self.r), ld(&self.ds)), ld(&self.ls.dx[x])); st(&mut self.bs[x], b0); let bown = self.bs[x].0[x] as i32; let base = only(b0, !bx); let bp = ld(&self.p);
        if self.xx.len() < k * k { self.xx.resize(k * k, Y0); self.yy.resize(k * k, Y0); }
        let (mut iv, mut dv, mut pv) = (std::mem::take(&mut self.iv), std::mem::take(&mut self.dv), std::mem::take(&mut self.pv)); let mut wo = [0i32; N]; let mut sz = [0i32; N]; let mut ys = [0u64; N]; let mut rk = [0u8; N];
        for (i, y) in Bits(tb.al).enumerate() { rk[y] = i as u8; let q = pc(self.b2[y]) as i32 + if G { self.ex[y] } else { 0 }; sz[i] = q; wo[i] = q; ys[i] = self.b2[y] & nx;
            if unt >> y & 1 == 0 { let j = self.ix[x][y] as usize; wo[i] = q - self.ls.dx[y].0[x] as i32 + if G { pc(self.b1[x] & self.b1[y]) as i32 } else { 0 }; st(&mut iv[i], only(self.sing(x, y), !bx)); st(&mut dv[i], ld(&self.dir[j])); if pb { st(&mut pv[i], ld(&self.pin[j >> 1])); } } else if G { iv[i] = self.pre[x]; dv[i] = iv[i]; iv[i].0[y] = self.ex[x] as u8; pv[i] = Y0; } else { iv[i] = Y0; dv[i] = Y0; pv[i] = Y0; } }
        let mut ok = [0u64; N]; let mut mn = all8(255); let mut mno = i32::MAX; let mut mx = zer(); let mut mxo = 0i32; let mut gone = false; let two = tb.m == 2; let mut cnt = 0u64; let off = if c.fault == 11 { 0 } else { !0u64 };
        let b3x = self.b3[x]; let mut odd = [0u64; N]; let dsx = sb(ld(&self.ds), ld(&self.ls.dx[x])); let all = c.all; // odd[i] = members b for which the pair rules of girth 5 do not hold: common neighbour, adjacent, or a member at distance 3 from x
        let xx = self.xx.as_mut_ptr(); let yy = self.yy.as_mut_ptr();
        for (i, a) in Bits(tb.al).enumerate() { let bi = ad(base, ld(&iv[i & 63])); let wi = bown + wo[i & 63]; let bpi = ad(bp, ld(&pv[i & 63])); let ua = unt >> a & 1 == 1;
            for b in Bits(tb.p(a) & above(a)) { let j = rk[b & 63] as usize & 63; cnt += 1; let un = pc(ys[i & 63] | ys[j]) as i32; let mut own = wi + wo[j] - un; let od = G && c.fault != 23 && (self.b2[a] >> b | b3x >> a | b3x >> b) & 1 == 1; if G { own += 2 * (self.b1[a] >> b & 1) as i32; } let mut good = own <= f;
                if good { let free = ua || unt >> b & 1 == 1 || od; let id = if free { 0 } else { self.pair(a, b, pb) }; // untouched members: nothing on top
                    let xv = if free { zer() } else { let t1 = ld(&self.t1[id & 2047]); addm(ld(&self.t0[id & 2047]), nx, t1) }; let mut t = ad(bi, ld(&iv[j])); let mut xv = xv;
                    if od { odd[i & 63] |= bit(b); odd[j] |= bit(a); if over(t, fv) == 0 { let w = self.whole(x, bit(a) | bit(b), all); let u = only(sb(sb(ad(w, dsx), ld(&self.ls.dx[a])), ld(&self.ls.dx[b])), !bx); xv = sb(u, t); t = u; } } else { t = ad(t, xv); } good = over(t, fv) == 0;
                    if good && pb { let yv = if free { zer() } else { addm(ld(&self.tq[id & 2047]), bx, all8(self.tn[id & 2047])) }; good = over(ad(ad(bpi, ld(&pv[j])), yv), kv) == 0; if !two { st(unsafe { &mut *yy.add(i * k + j) }, yv); } }
                    if good { mx = mx8(mx, t); mxo = mxo.max(own); if two { mn = mn8(mn, ad(ld(&dv[i & 63]), ld(&dv[j]))); mno = mno.min(sz[i & 63] + sz[j] - un); } else { st(unsafe { &mut *xx.add(i * k + j) }, xv); ok[i & 63] |= bit(b); ok[j] |= bit(a); } } }
                if !good && two { gone = true; *tb.pm(a) &= !bit(b); *tb.pm(b) &= !bit(a); } } }
        if two { if gone { tb.al = 0; for j in 0..L { tb.al |= nz(lw(&tb.pa[j]), j); } } }
        else { let x2 = |i: usize, j: usize| ld(unsafe { &*xx.add(i * k + j) }); let y2 = |i: usize, j: usize| ld(unsafe { &*yy.add(i * k + j) });
            for (i, a) in Bits(tb.al).enumerate() { let bi = ad(base, ld(&iv[i & 63])); let wi = bown + wo[i & 63];
            for b in Bits(tb.p(a) & above(a)) { let j = rk[b & 63] as usize & 63; let q = tb.w(a & 63, b & 63) & above(b); if q == 0 { continue; }
                let good = if ok[i & 63] >> b & 1 == 1 { q & ok[i & 63] & ok[j] } else { 0 }; let mut bad = q & !good; cnt += pc(good) as u64;
                if good != 0 { let w = ad(ad(bi, ld(&iv[j])), x2(i, j)); let dij = ad(ld(&dv[i & 63]), ld(&dv[j])); let wij = wi + wo[j]; let yij = ys[i & 63] | ys[j]; let sij = sz[i & 63] + sz[j]; let yb = ys[i & 63] & ys[j];
                    let pw = if pb { ad(ad(ad(bp, ld(&pv[i & 63])), ld(&pv[j])), y2(i, j)) } else { bp };
                    for e in Bits(good) { let l = rk[e & 63] as usize & 63; let un = pc(yij | ys[l]) as i32; let mut own = wij + wo[l] - un;
                        if G && (odd[i & 63] >> b | odd[i & 63] >> e | odd[j] >> e) & 1 == 1 { // from the graph itself
                            own += 2 * ((self.b1[a] >> b & 1) + (self.b1[a] >> e & 1) + (self.b1[b] >> e & 1)) as i32; if own > f || over(ad(w, ld(&iv[l])), fv) != 0 { bad |= bit(e); continue; }
                            let u = self.whole(x, bit(a) | bit(b) | bit(e), all); let t = only(sb(sb(sb(ad(u, dsx), ld(&self.ls.dx[a])), ld(&self.ls.dx[b])), ld(&self.ls.dx[e])), !bx); if over(t, fv) != 0 { bad |= bit(e); continue; }
                            mn = mn8(mn, ad(dij, ld(&dv[l]))); mno = mno.min(sij + sz[l] - un); mx = mx8(mx, t); mxo = mxo.max(own); continue; }
                        let t = ad(ad(ad(w, ld(&iv[l])), x2(i, l)), x2(j, l)); let ov = over(t, fv);
                        // ends reached through all three new edges were counted off once too often
                        if own > f || (ov != 0 && { let s3 = yb & ys[l] & off; ov & !s3 != 0 || over(less1(t, s3), fv) != 0 }) { bad |= bit(e); continue; }
                        if pb && over(ad(ad(ad(pw, ld(&pv[l])), y2(i, l)), y2(j, l)), kv) != 0 { bad |= bit(e); continue; }
                        mn = mn8(mn, ad(dij, ld(&dv[l]))); mno = mno.min(sij + sz[l] - un); mx = mx8(mx, t); mxo = mxo.max(own);
                    } }
                if bad != 0 { gone = true; *tb.wm(a, b) &= !bad; *tb.wm(b, a) &= !bad; for e in Bits(bad) { *tb.wm(a, e) &= !bit(b); *tb.wm(e, a) &= !bit(b); *tb.wm(b, e) &= !bit(a); *tb.wm(e, b) &= !bit(a); } }
            } } if gone { tb.unite::<L>(); } }
        self.iv = iv; self.dv = dv; self.pv = pv;
        if c.fault == 12 { mn = plus1(mn, over(mn, zer())); if mno < i32::MAX && mno > 0 { mno += 1; } }
        self.stars += cnt; st(&mut self.mx[x], mx); self.mxo[x] = mxo; if mno < i32::MAX && !c.nodd { self.waste(x, setb(mn, bx, mno as u8)); }
        gone
    }
    // new lower bound for the waste of x
    #[inline(always)]
    // [3.8]
    fn waste(&mut self, x: usize, v: B) { let v = mx8(v, ld(&self.ls.dx[x])); let ds = ad(sb(ld(&self.ds), ld(&self.ls.dx[x])), v); st(&mut self.ds, ds); st(&mut self.ls.dx[x], v); }
    // What t can bring within reach: gt[t][m] = m and what follows after a new edge t-m, far[t] = all of that together;
    // rt[x][t] = ends of paths of length <=2 from t if x-t is new (x then uses up one place in the star of t)
    #[inline(always)]
    // [3.10]
    fn reach<const L: usize>(&mut self, s: &St, t: usize, act: u64, more: u64) {
        let mut far = 0u64; let two = more >> t & 1 == 1; let mut old = self.b2[t]; for i in 0..(s.deg[t] & 3) as usize { old |= s.cand[self.nb[t][i] as usize & 63]; }
        let mut ac = [all64(old); L]; let a = s.cand[t] & act; let (pt, gt, rt) = (self.pt.as_ptr() as *const u64, self.gt[t].as_mut_ptr() as *mut u64, self.rt.as_mut_ptr() as *mut u64);
        for m in Bits(a) { let g = self.b1[m & 63] | if more >> m & 1 == 1 { unsafe { *pt.add(m * 8 * S + t) & s.cand[m & 63] } } else { 0 }; unsafe { *gt.add(m) = g; } far |= g;
            if two { let pm = unsafe { *pt.add(t * 8 * S + m) }; let gv = all64(g); for j in 0..L { ac[j] = unsafe { _mm512_mask_or_epi64(ac[j], mk(pm, j), ac[j], gv) }; } } }
        self.far[t] = if self.fault == 13 { 0 } else { far }; let mut o = std::mem::MaybeUninit::<[Z8; L]>::uninit(); let op = o.as_mut_ptr() as *mut u64; for j in 0..L { unsafe { _mm512_store_si512(op.add(8 * j) as *mut _, ac[j]); } }
        for x in Bits(a) { unsafe { *rt.add(x * 8 * S + t) = *op.add(x); } }
    }
    // Every uncovered u must get a path of length <=3 from x. Servers: the new star of x, the new star of a present neighbour, one new edge
    // at distance 2. None: dead (false). Exactly one: that one must do it (n2: star of x, n1: star of a neighbour, n0: the edge itself).
    #[inline(always)]
    // [3.10]
    fn serve<const L: usize>(&mut self, s: &St, x: usize, u: u64, act: u64) -> bool {
        let a = s.cand[x] & act; let mut any = 0u64;
        if a != 0 { let mut v = zer(); for j in 0..L { v = unsafe { _mm512_mask_or_epi64(v, mk(a, j), v, lw(&self.rt[x & 63][j])) }; } any = (unsafe { _mm512_reduce_or_epi64(v) }) as u64; }
        let (mut one, mut two) = (any, 0u64); let nx = self.nb[x & 63];
        for i in 0..4 { let m = nx[i] as usize & 63; if m == Z { break; } let q = self.far[m]; two |= one & q; one |= q; let nm = self.nb[m]; for j in 0..4 { let y = nm[j] as usize & 63; if y != x { let q = s.cand[y]; two |= one & q; one |= q; } } }
        if u & !one != 0 { return false; }
        let e = u & !two; if e == 0 { return true; }
        self.n2[x & 63] |= e & any;
        for i in 0..4 { let m = nx[i] as usize & 63; if m == Z { break; } self.n1[m] |= e & self.far[m]; let nm = self.nb[m]; for j in 0..4 { let y = nm[j] as usize & 63; if y != x { self.n0[y] |= e & s.cand[y]; } } }
        true
    }
    // those demands on x whose servers are not the same as at the last visit (new demands included)
    #[inline(always)] fn news<const L: usize>(&mut self, x: usize, a: u64) -> (u64, u64) {
        let (n2, n1) = (all64(self.n2[x]), all64(self.n1[x])); let (mut d2, mut d1) = (zer(), zer());
        for j in 0..L { let k = mk(a, j); unsafe {
            let v = _mm512_maskz_and_epi64(k, lw(&self.rt[x][j]), n2); d2 = or(d2, _mm512_xor_si512(v, lw(&self.lr[x][j]))); sw(&mut self.lr[x][j], v);
            let v = _mm512_maskz_and_epi64(k, lw(&self.gt[x][j]), n1); d1 = or(d1, _mm512_xor_si512(v, lw(&self.lg[x][j]))); sw(&mut self.lg[x][j], v); } }
        unsafe { (_mm512_reduce_or_epi64(d2) as u64 & self.n2[x], _mm512_reduce_or_epi64(d1) as u64 & self.n1[x]) }
    }
    // pair table of x by vertices ("any untouched" is written as the set rp)
    #[inline(always)]
    fn spread<const L: usize>(&mut self, x: usize, unt: u64, rp: u64) {
        let tb = &self.ls.tab[x]; let pt = &mut self.pt[x]; if rp == 0 { for j in 0..L { pt[j] = tb.pa[j]; } return; }
        let (uv, rv) = (all64(unt), all64(rp)); for j in 0..L { let q = lw(&tb.pa[j]); sw(&mut pt[j], unsafe { _mm512_mask_or_epi64(q, _mm512_test_epi64_mask(q, uv), q, rv) }); }
        let q = tb.p(low(rp)); for t in Bits(rp) { pt[t / 8].0[t & 7] = (q & !unt) | if q & unt != 0 { rp & !bit(t) } else { 0 }; }
    }
}
// Are two different 4-cycles closer together than allowed (see Cfg::qm)? Adding edges never repairs that. The graph has no triangles.
// [3.2]
fn quads_close(a: &[u64], qm: u8) -> bool {
    let n = a.len(); let mut own = [0u64; N]; // own[v] = the vertex set of the 4-cycle through v
    for x in 0..n { for y in 0..x { let c = a[x] & a[y]; if pc(c) < 2 { continue; } if pc(c) > 2 { return true; } let q = c | bit(x) | bit(y); for v in Bits(q) { if own[v] != 0 && own[v] != q { return true; } own[v] = q; } } }
    if qm >= 2 { for v in 0..n { if own[v] != 0 { for u in Bits(a[v]) { if own[u] != 0 && own[u] != own[v] { return true; } } } } }
    if qm >= 3 { for v in 0..n { let mut q = 0; for u in Bits(a[v]) { if own[u] != 0 { if q != 0 && q != own[u] { return true; } q = own[u]; } } } }
    false
}
// vertices on 4-cycles
// [1]
fn quads(a: &[u64]) -> u64 { let mut q = 0; for x in 0..a.len() { for y in 0..x { let c = a[x] & a[y]; if pc(c) > 1 { q |= bit(x) | bit(y) | c; } } } q }
// the same state with new names: unsaturated vertices with edges first, then the untouched ones, then the saturated ones
// [2]
fn arrange(c: &Cfg, s: &St) -> St {
    let mut o: Vec<usize> = (0..c.n).collect(); o.sort_by_key(|&v| (if s.deg[v] == 0 { 1 } else if (s.deg[v] as usize) < c.d { 0 } else { 2 }, v)); let mut p = [0usize; N]; for (i, &v) in o.iter().enumerate() { p[v] = i; }
    let map = |q: u64| { let mut z = 0; for y in Bits(q) { z |= bit(p[y]); } z }; let mut t = St::new(c);
    for v in 0..c.n { let w = p[v]; t.adj[w] = map(s.adj[v]); t.cand[w] = map(s.cand[v]); t.deg[w] = s.deg[v]; for i in 0..4 { t.nb[w][i] = if s.nb[v][i] as usize == Z { Z as u8 } else { p[s.nb[v][i] as usize] as u8 }; } }
    if let Some(h) = &s.truth { let mut m = [0u64; N]; for v in 0..c.n { m[p[v]] = map(h[v]); } t.truth = Some(Box::new(m)); } t
}
// L = number of blocks needed for the unsaturated vertices; it can only grow while untouched vertices are touched
fn close5(c: &Cfg, s: &mut St, w: &mut K5, src: Option<&L5>, known: &dyn Fn(&[u64]) -> bool) -> V {
    w.closures += 1; w.fault = c.fault; let mut src = src; let mut first = true; assert!(c.n <= 8 * S);
    loop {
        let mut act = 0u64; let mut u = 0; for v in 0..c.n { if (s.deg[v] as usize) < c.d { if s.deg[v] > 0 { act |= bit(v); } else if u < 6 { u += 1; act |= bit(v); } } }
        let l = if act == 0 { 1 } else { (71 - act.leading_zeros() as usize) / 8 };
        let r = if c.girth < 5 { match l { 0..=5 => close6::<5, true>(c, s, w, &mut src, &mut first, known), _ => close6::<7, true>(c, s, w, &mut src, &mut first, known) } }
            else { match l { 0..=3 => close6::<3, false>(c, s, w, &mut src, &mut first, known), 4 => close6::<4, false>(c, s, w, &mut src, &mut first, known), 5 => close6::<5, false>(c, s, w, &mut src, &mut first, known), 6 => close6::<6, false>(c, s, w, &mut src, &mut first, known), _ => close6::<7, false>(c, s, w, &mut src, &mut first, known) } };
        if r != V::Grow { return r; }
    }
}
// which vertex may take its untouched neighbours first (a choice without loss of generality): the largest value wins
// [3.4, 4.6]
fn pref(c: &Cfg, s: &St, tab: Option<&Tb>, x: usize, q: u64) -> (i64, u64) {
    let h = if c.ws != 0 { mix(c.ws.wrapping_mul(0x9E37_79B9_7F4A_7C15) ^ s.adj[x] ^ (x as u64)) } else { x as u64 }; let m = c.d as i64 - s.deg[x] as i64; let stars = tab.map_or(0, |t| t.count(S) as i64);
    let near = Bits(s.adj[x]).map(|y| s.deg[y] as i64).sum::<i64>();
    (match c.wm { 0 => 0, 1 => -(x as i64), 2 => m, 3 => -m, 4 => stars, 5 => -stars, 6 => pc(q) as i64, 7 => -(pc(q) as i64), 8 => near, 9 => -near, 10 => pc(q) as i64 * 100000 - stars, 11 => -m * 100000 - stars, 12 => m * 100000 - stars, _ => 0 }, h)
}
// [3]
fn close6<const L: usize, const G: bool>(c: &Cfg, s: &mut St, w: &mut K5, src: &mut Option<&L5>, first: &mut bool, known: &dyn Fn(&[u64]) -> bool) -> V {
    let n = c.n; let d = c.d; let fv = all8(c.f); let pb = c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32;
    'edges: loop {
        let mut unsat = 0u64; let mut unt = 0u64; for v in 0..n { if (s.deg[v] as usize) < d { unsat |= bit(v); } if s.deg[v] == 0 { unt |= bit(v); } }
        let nunt = pc(unt); let t0 = if unt != 0 { low(unt) } else { Z }; let touched = unsat & !unt; let rp = low_n(unt, 4); let act = touched | rp; let hi = if rp != 0 { 63 - rp.leading_zeros() as usize } else { Z };
        if L < S && act >> (8 * L) != 0 { return V::Grow; } // the rows have a fixed length in memory: go on with a larger L
        if !*first && known(&s.adj[..n]) { return V::Known; } *first = false;
        // ---- the present graph
        w.passes += 1; w.eval(c, s); if over(ld(&w.r), fv) != 0 { dead5!(s, w, 0, "r too large"); }
        if !G { for v in 0..n { if pc(w.b2[v]) as i32 != 1 + s.deg[v] as i32 + w.ts[v] - (w.quad >> v & 1) as i32 { dead5!(s, w, 1, "short cycle"); } } }
        else { if c.girth >= 4 { for v in 0..n { for a in Bits(s.adj[v]) { if s.adj[a] & s.adj[v] != 0 { dead5!(s, w, 1, "triangle"); } } } } if c.qm > 0 && quads_close(&s.adj[..n], c.qm) { dead5!(s, w, 1, "4-cycles too close"); } }
        if c.girth >= 6 { for v in 0..n { if w.pent(v) > 0 { dead5!(s, w, 1, "pentagon"); } } }
        if c.kmax < 255 { for v in 0..n { let p = w.pent(v) as u8; w.p.0[v] = p; if p > c.kmax { dead5!(s, w, 1, "too many pentagons"); } }
            if !c.forb.is_empty() { for v in 0..n { if w.p.0[v] == c.kmax && c.forb.contains(&shape(&s.adj[..n], v)) { dead5!(s, w, 7, "earlier shape"); } } } }
        if unsat == 0 { return V::Solved; }
        // ---- wastes known from the earlier graph stay valid where the star of x is still complete
        { let mut ds = zer(); for x in 0..n { let keep = touched >> x & 1 == 1 && !c.nodd && match src { Some(o) => o.adj[x] == s.adj[x], None => w.ls.adj[x] == s.adj[x] };
            if !keep { w.ls.dx[x] = Y0; } else { if let Some(o) = src { w.ls.dx[x] = o.dx[x]; } ds = ad(ds, ld(&w.ls.dx[x])); } } st(&mut w.ds, ds); }
        let rb = ad(ld(&w.r), ld(&w.ds)); if over(rb, fv) != 0 { dead5!(s, w, 6, "sum of smallest wastes"); }
        // ---- single edges
        w.pairs::<G>(c, s, touched, unt, rb, pb);
        // ---- degree rule
        let mut forced = false; let mut wl: Option<(usize, u64)> = None; let mut wp = (i64::MIN, 0u64);
        for x in Bits(unsat) { let m = d as u32 - s.deg[x] as u32; if m == 0 { continue; } let k = pc(s.cand[x]); let kt = pc(s.cand[x] & !unt);
            if k < m { dead5!(s, w, 2, "too few candidates"); }
            if k == m { for y in Bits(s.cand[x]) { if s.cand[x] >> y & 1 == 1 { s.link(d, x, y); } } if (s.deg[x] as usize) < d { dead5!(s, w, 2, "forced edge impossible"); } forced = true; }
            else if kt < m && touched >> x & 1 == 1 { let p = pref(c, s, None, x, low_n(unt, (m - kt) as usize)); if p >= wp { wp = p; wl = Some((x, low_n(unt, (m - kt) as usize))); } } }
        if forced { continue 'edges; }
        if let Some((x, q)) = wl { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
        // ---- star tables: from the earlier graph where possible
        {
            let from = src.take(); let (okn, ount, oadj) = match from { Some(o) => (o.known, o.unt, o.adj), None => (w.ls.known, w.ls.unt, w.ls.adj) }; let nt = ount & !unt; w.ls.known = 0;
            let near = if G { w.near } else if c.girth >= 6 || c.fault == 15 { w.b3 } else { w.b2 }; let mut nr = R0; for y in 0..(8 * S).min(n) { nr[y / 8].0[y & 7] = !near[y]; }
            for x in Bits(touched) { let m = d - s.deg[x] as usize; let ln = s.adj[x] & !oadj[x];
                if okn >> x & 1 == 1 {
                    let mut old: *const Tb = match from { Some(o) => &o.tab[x], None => &w.ls.tab[x] };
                    if nt != 0 && unsafe { (*old).al } & ount != 0 {
                        if ln != 0 { if m >= 2 { w.build::<L, G>(c, s, x, unt); } continue; }
                        if from.is_none() { std::mem::swap(&mut w.tmp, &mut w.ls.tab[x]); old = &w.tmp; }
                        K5::rename::<L>(&mut w.ls.tab[x], unsafe { &*old }, ount, s.cand[x], nt, unt, c.fault); old = &w.ls.tab[x];
                    }
                    let tb: *mut Tb = &mut w.ls.tab[x];
                    match unsafe { Tb::inherit::<L>(tb, old, m, s.cand[x], ln, &near, &nr) } { None => dead5!(s, w, 4, "new edge in no star"),
                        Some(al) => if m == 1 { for y in Bits(s.cand[x] & touched & !al) { s.drop_c(x, y); } if s.cand[x] & unt != 0 && al & unt == 0 { for t in Bits(s.cand[x] & unt) { s.drop_c(x, t); } } }
                            else { check_tb(s, unt, x, &w.ls.tab[x], "inheritance"); if w.ls.tab[x].al == 0 { w.hot = x; dead5!(s, w, 4, "no admissible star"); } w.ls.known |= bit(x); } }
                    continue;
                }
                if m >= 2 { w.build::<L, G>(c, s, x, unt); }
            }
            w.ls.unt = unt; w.ls.adj = s.adj;
        }
        for x in Bits(w.ls.known) { w.spread::<L>(x, unt, rp); }
        // an untouched vertex as the middle of a path: exact for touched ends, other untouched ends assumed possible
        if t0 < Z {
            let cx = s.cand[t0] & touched; let l: Vec<usize> = Bits(cx).collect(); let mut row = [0u64; N]; let nt = !bit(t0); let b0 = only(rb, nt);
            for i in 0..l.len() { let a = l[i]; let ba = sb(b0, ld(&w.ls.dx[a])); let near = if G { w.near[a] } else if c.girth >= 6 { w.b3[a] } else { w.b2[a] };
                for j in 0..i { let b = l[j]; if near >> b & 1 == 1 || pc(w.b2[a] & w.b2[b] & nt) as i32 + if G { w.ex[a] + w.ex[b] } else { 0 } > c.f as i32 { continue; }
                    if G { let u = sb(ad(ba, ad(ld(&w.pre[a]), ld(&w.pre[b]))), ld(&w.ls.dx[b])); if over(only(u, nt), fv) != 0 { continue; } if c.fault != 23 && w.b2[a] >> b & 1 == 1 { let q = w.whole(t0, bit(a) | bit(b), c.all); if over(sb(sb(ad(q, ld(&w.ds)), ld(&w.ls.dx[a])), ld(&w.ls.dx[b])), fv) != 0 { continue; } } else if over(only(ad(u, w.cross(t0, a, b)), nt), fv) != 0 { continue; } }
                    else if over(ad(sb(ba, ld(&w.ls.dx[b])), only(w.cross(t0, a, b), nt)), fv) != 0 { continue; } if pb && over(ad(ld(&w.p), w.pent2(t0, a, b)), all8(c.kmax)) != 0 { continue; } row[a] |= bit(b); row[b] |= bit(a); } }
            for u in Bits(rp) { let p = &mut w.pt[u]; for &y in &l { p[y / 8].0[y & 7] = row[y] | (rp & !bit(u)); } for t in Bits(rp & !bit(u)) { p[t / 8].0[t & 7] = cx | (rp & !bit(u) & !bit(t)); } }
        }
        // ---- fixpoint of supports and star tables; the graph does not change in here
        let mut more = 0u64; for v in 0..n { if (s.deg[v] as usize) + 1 < d { more |= bit(v); } } for x in Bits(touched) { w.lr[x] = R0; w.lg[x] = R0; }
        let look_u = c.all & !unt | if nunt > 4 { bit(hi) } else { rp }; let mask = c.all & !unt | if t0 < Z { bit(t0) } else { 0 };
        w.far = [0; N]; let mut seen = w.ds; let mut untested = touched; let mut dirty = touched; let mut stale = 0u64; let mut start = true; w.sweeps += 1;
        loop {
            w.rounds += 1; for t in Bits(act) { w.reach::<L>(s, t, act, more); }
            w.n0 = [0; N]; w.n1 = [0; N]; w.n2 = [0; N];
            let hot = mask & if w.hot < n { bit(w.hot) } else { 0 };
            for x in Bits(hot).chain(Bits(mask & !hot)) { let u = look_u & !w.b3[x] & !bit(x); if u != 0 && !w.serve::<L>(s, x, u, act) { w.hot = x; dead5!(s, w, 3, "pair without support"); } }
            let mut again = false; let mut wlog: Option<(usize, u64)> = None; let mut forced: Vec<(usize, usize)> = vec![]; let mut wq = (i64::MIN, 0u64);
            for x in Bits(touched) {
                for u in Bits(w.n0[x]) { forced.push((x, u)); }
                let m = d - s.deg[x] as usize; let cx = s.cand[x]; let a = cx & act; let (al, ic); let (d2, d1) = w.news::<L>(x, a);
                if d2 | d1 == 0 && !start && dirty >> x & 1 == 0 && w.lc[x] == cx { continue; }
                if m == 1 {
                    let mut q = (cx & touched) | if cx & unt != 0 { bit(t0) } else { 0 }; for u in Bits(d2) { q &= lanes_of(&w.rt[x], bit(u), a, L); } for u in Bits(d1) { q &= lanes_of(&w.gt[x], bit(u), a, L); }
                    al = q; ic = if q & q.wrapping_sub(1) == 0 { q } else { 0 };
                } else {
                    let tb = unsafe { &mut *(&mut w.ls.tab[x] as *mut Tb) }; let mut ch = dirty >> x & 1 == 1; let was = tb.al; let mut cut = false;
                    if tb.al & !cx != 0 { tb.within::<L>(cx); cut = true; }
                    for u in Bits(d2) { cut |= tb.meet::<L>(lanes_of(&w.rt[x], bit(u), a, L)); } for u in Bits(d1) { cut |= tb.meet::<L>(lanes_of(&w.gt[x], bit(u), a, L)); }
                    check_tb(s, unt, x, tb, "demands"); ch |= cut; if cut { stale |= bit(x); }
                    al = tb.al; if al == 0 { w.hot = x; dead5!(s, w, 4, "no admissible star"); }
                    ic = if ch { tb.common(L) } else { 0 }; if ch { again |= !start || cut || was != al; w.spread::<L>(x, unt, rp); }
                }
                if al == 0 { w.hot = x; dead5!(s, w, 4, "no admissible star"); }
                for y in Bits(cx & !al & !unt) { s.drop_c(x, y); again = true; }
                if cx & unt != 0 && al & unt == 0 { for t in Bits(cx & unt) { s.drop_c(x, t); } again = true; }
                w.lc[x] = s.cand[x]; for y in Bits(ic & !unt) { forced.push((x, y)); } if ic & unt != 0 { let p = pref(c, s, if m > 1 { Some(&w.ls.tab[x]) } else { None }, x, ic & unt); if p >= wq { wq = p; wlog = Some((x, ic & unt)); } }
            }
            dirty = 0; start = false;
            if !forced.is_empty() { for (a, b) in forced { if s.adj[a] >> b & 1 == 1 { continue; } if s.cand[a] >> b & 1 == 0 { dead5!(s, w, 5, "forced edge impossible"); } s.link(d, a, b); } continue 'edges; }
            if let Some((x, q)) = wlog { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
            for x in Bits(unt) { if (pc(s.cand[x]) as usize) < d { dead5!(s, w, 2, "too few candidates"); } }
            if again { continue; }
            // ---- exact tests, smallest tables first; back to the bit rules as soon as enough has changed
            let mut ord: Vec<(usize, usize)> = Bits(untested & w.ls.known).map(|x| (w.ls.tab[x].count(L), x)).collect(); ord.sort_unstable(); let mut spent = 0;
            if !c.nodd { for x in Bits(touched & !w.ls.known) { let mut q = all8(255); let cx = s.cand[x]; if cx & unt != 0 { q = if G { ld(&w.pre[x]) } else { zer() }; } for y in Bits(cx & touched) { q = mn8(q, ld(&w.dir[w.ix[x][y] as usize])); } w.waste(x, q); } }
            untested &= w.ls.known;
            let mut full = false;
            for (len, x) in ord { if again && spent > c.batch { break; } if len as u64 > w.left { full = true; break; } w.left -= len as u64; untested &= !bit(x); stale &= !bit(x); spent += len; if w.exact::<L, G>(c, x, unt, pb) { again = true; dirty |= bit(x); check_tb(s, unt, x, &w.ls.tab[x], "exact test"); } }
            if again { continue; }
            if full { return V::Open; } // only for children that are stored: they are closed again when their turn comes
            // ---- the wastes may have grown: totals, single edges, and the tables whose largest totals could now pass the limit
            if c.nodd { return V::Open; }
            let rb = ad(ld(&w.r), ld(&w.ds)); if over(rb, fv) != 0 { dead5!(s, w, 6, "sum of smallest wastes"); }
            if over(sb(ld(&w.ds), ld(&seen)), zer()) != 0 {
                seen = w.ds;
                for x in Bits(touched) { let bx = sb(rb, ld(&w.ls.dx[x])); for y in Bits(s.cand[x] & touched & above(x)) { if over(ad(bx, w.sing(x, y)), fv) != 0 { s.drop_c(x, y); again = true; } } }
                for x in Bits(w.ls.known) { let b = sb(rb, ld(&w.ls.dx[x])); let mut dl = Y0; st(&mut dl, sb(b, ld(&w.bs[x]))); if over(ad(ld(&w.mx[x]), only(ld(&dl), !bit(x))), fv) != 0 || w.mxo[x] + dl.0[x] as i32 > c.f as i32 { untested |= bit(x); } }
            }
            if c.strict { untested |= stale & w.ls.known; }
            if !again && untested == 0 { return V::Open; }
        }
    }
}
// ---------- isomorphism: merge only on an explicit, verified relabelling ----------
#[inline(always)]
fn mix(mut x: u64) -> u64 { x ^= x >> 30; x = x.wrapping_mul(0xbf58476d1ce4e5b9); x ^= x >> 27; x = x.wrapping_mul(0x94d049bb133111eb); x ^ (x >> 31) }
// number of different values (small open-addressing table instead of sorting)
fn distinct(c: &[u64]) -> usize {
    let mut t = [0u8; 256]; let mut k = 0;
    for i in 0..c.len() { let mut h = (c[i] as usize ^ (c[i] >> 32) as usize) & 255; loop { let e = t[h]; if e == 0 { t[h] = i as u8 + 1; k += 1; break; } if c[e as usize - 1] == c[i] { break; } h = (h + 1) & 255; } }
    k
}
fn refine(n: usize, adj: &[u64], c: &mut [u64; N]) -> u64 {
    let mut cnt = distinct(&c[..n]);
    loop {
        let mut e = [0u64; N]; for v in 0..n { e[v] = mix(c[v] ^ 0x9e3779b97f4a7c15); }
        let mut d = [0u64; N];
        for v in 0..n { let mut s = 0u64; let mut k = adj[v]; while k != 0 { s = s.wrapping_add(e[k.trailing_zeros() as usize & 63]); k &= k - 1; } d[v] = mix(c[v].wrapping_mul(3).wrapping_add(mix(s))); }
        *c = d;
        let k = distinct(&c[..n]);
        if k == cnt { break; }
        cnt = k;
        if k == n { break; }
    }
    let mut h = cnt as u64;
    for v in 0..n { h = h.wrapping_add(mix(c[v] ^ 0x5555)); }
    mix(h)
}
// Isolated vertices are interchangeable, and so are degree-1 vertices with the same neighbour: number them, so that
// they never have to be matched by search. (If two graphs are isomorphic, some isomorphism respects these numbers.)
fn colour_init(n: usize, adj: &[u64]) -> [u64; N] {
    let mut c = [0u64; N]; let mut k = 1000; let mut one = 0u64;
    for v in 0..n { let g = pc(adj[v]); c[v] = 1 + g as u64; if g == 0 { c[v] = k; k += 1; } if g == 1 { one |= bit(v); } }
    for v in Bits(one) { c[v] = 100 + pc(adj[low(adj[v])] & one & (bit(v) - 1)) as u64; }
    c
}
fn colour0(n: usize, adj: &[u64]) -> ([u64; N], u64) { let mut c = colour_init(n, adj); let h = refine(n, adj, &mut c); (c, h) }
// [4.1]
fn iso(n: usize, a: &[u64], ca: &[u64; N], b: &[u64], cb: &[u64; N], budget: &mut i64) -> Option<bool> {
    let mut va: Vec<(u64, usize)> = (0..n).map(|v| (ca[v], v)).collect(); va.sort_unstable();
    let mut vb: Vec<(u64, usize)> = (0..n).map(|v| (cb[v], v)).collect(); vb.sort_unstable();
    for i in 0..n { if va[i].0 != vb[i].0 { return Some(false); } }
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
// states of one edge count, n words each
#[derive(Default)]
struct Pool { g: Vec<u64>, h: HashMap<u64, Vec<u32>>, unsure: u64 }
impl Pool {
    fn len(&self, n: usize) -> usize { self.g.len() / n }
    fn get(&self, n: usize, i: usize) -> &[u64] { &self.g[i * n..(i + 1) * n] }
    fn insert_col(&mut self, n: usize, adj: &[u64], col: &([u64; N], u64), budget: i64) -> bool {
        if let Some(b) = self.h.get(&col.1) {
            for &i in b.iter() {
                let a2 = &self.g[i as usize * n..(i as usize + 1) * n]; let (c2, _) = colour0(n, a2);
                let mut bu = budget;
                match iso(n, adj, &col.0, a2, &c2, &mut bu) { Some(true) => return false, None => self.unsure += 1, _ => {} }
            }
        }
        let k = (self.g.len() / n) as u32; self.h.entry(col.1).or_default().push(k); self.g.extend_from_slice(&adj[..n]);
        true
    }
    fn insert(&mut self, n: usize, adj: &[u64], budget: i64) -> bool { let c = colour0(n, adj); self.insert_col(n, adj, &c, budget) }
}

// plain check, independent of the engine's data
// [4.7]
fn bfs_ok(n: usize, d: usize, adj: &[u64]) -> bool {
    for s in 0..n {
        if pc(adj[s]) as usize != d || adj[s] >> s & 1 == 1 { return false; }
        for y in Bits(adj[s]) { if y >= n || adj[y] >> s & 1 == 0 { return false; } }
        let mut dist = vec![99usize; n]; dist[s] = 0; let mut q = vec![s]; let mut i = 0;
        while i < q.len() { let x = q[i]; i += 1; for y in 0..n { if adj[x] >> y & 1 == 1 && dist[y] == 99 { dist[y] = dist[x] + 1; q.push(y); } } }
        if dist.iter().any(|&x| x > 3) { return false; }
    }
    true
}

// ---------- cases ----------
#[derive(Clone)]
struct Case { name: String, cfg: Cfg, start: Vec<Vec<u64>> }
fn edge(a: &mut [u64], x: usize, y: usize) { a[x] |= bit(y); a[y] |= bit(x); }
fn base_cfg(n: usize, d: usize) -> Cfg { Cfg { n, d, f: (moore(d) - n) as u8, all: bit(n) - 1, girth: 3, kmax: 255, look: 1, xkid: 9000, rule: 0, stop: 1, exact: 9000, look2: 0, dd: false, dd2: false, nodd: false, eps: 0.0, rs: 0, re: 0, rk: 5, lt: 0.0, ab: 1e9, k0: 1 << 40, kb: 1 << 40, red: false, wm: 0, ws: 0, strict: false, lookh: 0, maxh: 3, quad: 0, qm: 0, forb: vec![], batch: 300, slow: false, fault: 0 } }
// limits hold for a partial graph?
// [1]
fn legal(c: &Cfg, a: &[u64]) -> bool {
    let s = St::from_adj(c, a); let mut w = Work::new(); w.load(c, &s);
    let mut t = [0u64; N]; w.eval(c, &mut t); if V2::ld(&w.tr).over(c.f) != 0 { return false; }
    let mut p = 0; for v in 0..c.n { if c.girth >= 5 && pc(w.t2[v]) as i32 != 1 + s.deg[v] as i32 + w.ts[v] - (c.quad >> v & 1) as i32 { return false; } p = p.max(w.pent(v)); }
    !(c.girth >= 5 && c.kmax < 255 && p > c.kmax as u32) && !(c.girth >= 6 && p > 0)
}
// [1]
fn cases(n: usize, d: usize) -> Vec<Case> {
    let mut v = vec![]; let b = base_cfg(n, d); let f = b.f as usize;
    // a triangle costs 2d at each of its vertices, a 4-cycle d+1
    if f >= 2 * d { let mut a = vec![0u64; n]; edge(&mut a, 0, 1); edge(&mut a, 1, 2); edge(&mut a, 0, 2); for i in 3..=d { if i < n { edge(&mut a, 0, i); } } v.push(Case { name: "c3".into(), cfg: b.clone(), start: vec![a] }); }
    if f >= d + 1 && n > d + 1 { let mut a = vec![0u64; n]; edge(&mut a, 0, 1); edge(&mut a, 1, 2); edge(&mut a, 2, 3); edge(&mut a, 3, 0); for i in 4..=d + 1 { edge(&mut a, 0, i); } v.push(Case { name: "c4".into(), cfg: Cfg { girth: 4, ..b.clone() }, start: vec![a] }); }
    if f >= d + 1 && n >= 4 * (d - 1) { let mut a = vec![0u64; n]; for i in 0..4 { edge(&mut a, i, (i + 1) % 4); for j in 0..d - 2 { edge(&mut a, i, 4 + i * (d - 2) + j); } } v.push(Case { name: "q1".into(), cfg: Cfg { girth: 5, quad: 15, ..b.clone() }, start: vec![a] }); }
    if f >= d + 1 {
        // at least two 4-cycles: v2 = two with a common vertex (sharing exactly a vertex, an edge, a path of length 2), otherwise all 4-cycles are
        // disjoint and d1, d2, d3 = the closest two are at distance 1, 2, 3 (more is impossible with diameter <= 3)
        let g = |e: &[(usize, usize)]| { let mut a = vec![0u64; n]; for &(x, y) in e { edge(&mut a, x, y); } a }; let two = [(0, 1), (1, 2), (2, 3), (3, 0), (4, 5), (5, 6), (6, 7), (7, 4)];
        let mut st = vec![]; if n >= 5 && d >= 3 { st.push(g(&[(0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4)])); } if n >= 6 && d >= 3 { st.push(g(&[(0, 1), (1, 2), (2, 3), (3, 0), (1, 4), (4, 5), (5, 0)])); } if n >= 7 && d >= 4 { st.push(g(&[(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (4, 5), (5, 6), (6, 0)])); }
        if !st.is_empty() { v.push(Case { name: "v2".into(), cfg: Cfg { girth: 4, ..b.clone() }, start: st }); }
        if n >= 8 { let mut e = two.to_vec(); e.push((0, 4)); v.push(Case { name: "d1".into(), cfg: Cfg { girth: 4, qm: 1, ..b.clone() }, start: vec![g(&e)] }); }
        if n >= 9 { let mut e = two.to_vec(); e.extend([(0, 8), (4, 8)]); v.push(Case { name: "d2".into(), cfg: Cfg { girth: 4, qm: 2, ..b.clone() }, start: vec![g(&e)] }); }
        // distance 3: the further neighbours of the eight vertices are all different
        if n >= 8 * (d - 1) { let mut e = two.to_vec(); for i in 0..8 { for j in 0..d - 2 { e.push((i, 8 + i * (d - 2) + j)); } } e.push((8, 8 + 4 * (d - 2))); v.push(Case { name: "d3".into(), cfg: Cfg { girth: 4, qm: 3, ..b.clone() }, start: vec![g(&e)] }); }
    }
    let l2 = 1 + d + d * (d - 1);
    if n >= l2 {
        let mut tree = vec![0u64; n]; for i in 1..=d { edge(&mut tree, 0, i); for j in 0..d - 1 { edge(&mut tree, i, d + 1 + (i - 1) * (d - 1) + j); } }
        for k in (0..=f / 2).rev() {
            let c = Cfg { girth: if k == 0 { 6 } else { 5 }, kmax: if k == 0 { 255 } else { k as u8 }, ..b.clone() };
            let mut lev = vec![tree.clone()];
            for _ in 0..k {
                let mut p = Pool::default();
                for a in &lev { for x in d + 1..l2 { for y in d + 1..x { if a[x] >> y & 1 == 0 && (pc(a[x]) as usize) < d && (pc(a[y]) as usize) < d { let mut e = a.clone(); edge(&mut e, x, y); if legal(&c, &e) { p.insert(n, &e, 100000); } } } } }
                lev = (0..p.len(n)).map(|i| p.get(n, i).to_vec()).collect();
            }
            let sp = SPLIT.load(Ordering::Relaxed);
            if sp > 0 && k > 0 && !lev.is_empty() {
                if sp == 2 { lev.reverse(); }
                let codes: Vec<u64> = lev.iter().map(|a| shape(a, 0)).collect(); for i in 0..codes.len() { for j in 0..i { if codes[i] == codes[j] { let es = |a: &Vec<u64>| { let mut e = vec![]; for x in 5..17 { for y in Bits(a[x]) { if y < x && y >= 5 { e.push(format!("{}{}-{}{}", ["A", "B", "C", "D"][(y - 5) / 3], (y - 5) % 3, ["A", "B", "C", "D"][(x - 5) / 3], (x - 5) % 3)); } } } e.join(",") }; println!("SAME CODE {} / {}", es(&lev[i]), es(&lev[j])); } } }
                for (i, a) in lev.iter().enumerate() { let r = 4 + 1; let _ = r; let mut e = vec![]; for x in 5..17 { for y in Bits(a[x]) { if y < x && y >= 5 { e.push(format!("{}{}-{}{}", ["A", "B", "C", "D"][(y - 5) / 3], (y - 5) % 3, ["A", "B", "C", "D"][(x - 5) / 3], (x - 5) % 3)); } } }
                    v.push(Case { name: format!("p{}s{}[{}]", k, i, e.join(",")), cfg: Cfg { forb: codes[..i].to_vec(), ..c.clone() }, start: vec![a.clone()] }); }
            } else if !lev.is_empty() { v.push(Case { name: format!("p{}", k), cfg: c, start: lev }); }
        }
    }
    v
}

// ---------- search ----------
fn add_star(c: &Cfg, s: &St, x: usize, st: u64) -> St { let mut k = s.clone(); for y in Bits(st) { k.link(c.d, x, y); } k }
// the admissible stars of x in canonical form (one missing neighbour: just the candidates)
fn singles(s: &St, x: usize, unt: u64) -> u64 { (s.cand[x] & !unt) | if s.cand[x] & unt != 0 { bit(low(unt)) } else { 0 } }
fn star_count(c: &Cfg, s: &St, l: &Lists, x: usize, unt: u64) -> usize { if c.d - s.deg[x] as usize == 1 { pc(singles(s, x, unt)) as usize } else { l.tab[x].count() } }
fn star_list(c: &Cfg, s: &St, l: &Lists, x: usize, unt: u64) -> Vec<u64> { if c.d - s.deg[x] as usize == 1 { Bits(singles(s, x, unt)).map(bit).collect() } else { l.tab[x].list() } }
// expand one state: children that must be kept, and finished graphs
fn expand(c: &Cfg, mut s: St, w: &mut Work, sols: &mut Vec<Vec<u64>>, known: &dyn Fn(&[u64]) -> bool) -> Vec<St> {
    let mut base = Lists::new(); let mut last = Lists::new();
    w.ls.reset(&s, s.untouched(c));
    loop {
        match close(c, &mut s, w, None) { V::Dead | V::Known | V::Grow => return vec![], V::Solved => { sols.push(s.adj[..c.n].to_vec()); return vec![]; } V::Open => {} }
        let unt = s.untouched(c);
        base.copy_from(&w.ls);
        let open: Vec<usize> = (0..c.n).filter(|&x| s.deg[x] > 0 && (s.deg[x] as usize) < c.d).collect(); assert!(!open.is_empty(), "no touched unsaturated vertex left: the graph is disconnected");
        let mut ord: Vec<(usize, usize)> = open.iter().map(|&x| (star_count(c, &s, &base, x, unt), x)).collect();
        ord.sort_unstable();
        if c.look2 > 0 {
            let mut o2: Vec<(usize, usize)> = ord.iter().skip(c.look).map(|&(l, x)| (((l as f64).ln() / (c.d - s.deg[x] as usize) as f64 * 1e6) as usize, x)).collect(); o2.sort_unstable(); o2.truncate(c.look2);
            ord.truncate(c.look); ord.extend(o2);
        } else { ord.truncate(c.look.max(1)); }
        let mut hop: Vec<(usize, usize, usize, u64)> = vec![];
        if c.lookh > 0 {
            let rp = low_n(unt, 4);
            for &x in &open { if c.d - s.deg[x] as usize == 1 { continue; } for &h in &w.oh[x] { let h = h & s.cand[x]; if h & rp != 0 && h & rp != rp { continue; }
                let q = (h & !unt) | if h & rp != 0 { bit(low(unt)) } else { 0 }; let k = pc(q) as usize; if k <= c.maxh { hop.push((k, star_count(c, &s, &base, x, unt), x, q)); } } }
            hop.sort_unstable(); hop.truncate(c.lookh);
        }
        let mut cl0 = [0u64; N]; for v in 0..c.n { cl0[v] = 1 + s.deg[v] as u64; } refine(c.n, &s.adj[..c.n], &mut cl0); // symmetry classes, nothing numbered
        let mut best_last = false; let mut best: Option<(f64, Vec<St>, Vec<Vec<u64>>)> = None; let e0 = edges(&s.adj[..c.n]) as f64;
        let mut forced: Option<St> = None;
        for &(_, _, x, q) in &hop {
            let mut kids: Vec<St> = vec![]; let mut done = vec![]; let mut prev = 0u64; let mut had = false;
            for t in Bits(q) {
                let hit = !had && s.truth.as_ref().map_or(false, |g| if unt >> t & 1 == 1 { g[x] & unt & !s.adj[x] != 0 } else { g[x] >> t & 1 == 1 }); had |= hit;
                let mut k = if hit { s.clone() } else { St { truth: None, ..s.clone() } };
                for z in Bits(prev) { k.drop_c(x, z); }
                if k.cand[x] >> t & 1 == 0 { continue; }
                k.link(c.d, x, t); prev |= if unt >> t & 1 == 1 { unt } else { bit(t) };
                match close(c, &mut k, w, Some(&base)) { V::Dead | V::Known | V::Grow => {} V::Solved => done.push(k.adj[..c.n].to_vec()), V::Open => { kids.push(k); if kids.len() == 1 { last.copy_from(&w.ls); } } }
            }
            let t = kids.len() + done.len();
            if t == 0 { return vec![]; }
            if t == 1 && done.is_empty() { forced = kids.pop(); break; }
            let new: Vec<bool> = kids.iter().map(|k| !known(&k.adj[..c.n])).collect(); let nn = new.iter().filter(|&&z| z).count();
            if nn == 0 { sols.extend(done); return vec![]; }
            let dl = kids.iter().zip(&new).filter(|z| *z.1).map(|z| edges(&z.0.adj[..c.n]) as f64 - e0).sum::<f64>() / nn as f64; let score = (nn as f64 + 0.1).ln() / dl;
            if best.as_ref().map_or(true, |b| score < b.0) { best = Some((score, kids, done)); best_last = false; }
        }
        if let Some(k) = forced { s = k; w.ls.copy_from(&last); continue; }
        for &(_, x) in &ord {
            if c.look == 0 && best.is_some() { break; }
            let mut kids = vec![]; let mut done = vec![];
            let lim = if c.rule == 0 { best.as_ref().map_or(usize::MAX, |b| b.0 as usize) } else { usize::MAX };
            // stars that differ by a symmetry of the state fixing x give isomorphic children: keep one of them
            let mut cl = cl0; cl[x] = mix(cl[x] ^ 0x77); refine(c.n, &s.adj[..c.n], &mut cl);
            let tc: Vec<u64> = Bits(c.all & !unt & !bit(x)).map(|v| cl[v]).collect(); let sym = s.truth.is_none() && tc.len() > 1 && distinct(&tc) < tc.len();
            let mut twins: HashMap<u64, Vec<(Vec<u64>, [u64; N])>> = HashMap::new();
            for q in star_list(c, &s, &base, x, unt) {
                if sym {
                    let mut key = pc(q & unt) as u64; for y in Bits(q & !unt) { key = key.wrapping_add(mix(cl[y])); }
                    let k = add_star(c, &s, x, q).adj[..c.n].to_vec(); let (ck, _) = colour0(c.n, &k); let e = twins.entry(key).or_default();
                    if e.iter().any(|(g, cg)| { let mut bu = 100; iso(c.n, &k, &ck, g, cg, &mut bu) == Some(true) }) { continue; }
                    e.push((k, ck));
                }
                let hit = s.truth.is_some() && matches_truth(&s, unt, x, q);
                let mut k = if hit { add_star(c, &s, x, q) } else { let t = St { truth: None, ..s.clone() }; add_star(c, &t, x, q) };
                match close(c, &mut k, w, Some(&base)) { V::Dead | V::Known | V::Grow => {} V::Solved => done.push(k.adj[..c.n].to_vec()), V::Open => { kids.push(k); if kids.len() == 1 { last.copy_from(&w.ls); } } }
                if kids.len() + done.len() >= lim { break; }
            }
            let new: Vec<bool> = if c.rule >= 4 { kids.iter().map(|k| !known(&k.adj[..c.n])).collect() } else { vec![true; kids.len()] }; let nn = new.iter().filter(|&&z| z).count();
            if c.rule >= 4 && nn == 0 { sols.extend(done); return vec![]; } // every child is stored already
            let t = kids.len() + done.len();
            let score = if t == 0 { -1.0 } else if c.rule >= 4 { let dl = kids.iter().zip(&new).filter(|z| *z.1).map(|z| edges(&z.0.adj[..c.n]) as f64 - e0).sum::<f64>() / nn as f64; (nn as f64 + 0.1).ln() / dl } else if c.rule & 1 == 0 { t as f64 } else { (t as f64).ln() / (kids.iter().map(|k| edges(&k.adj[..c.n]) as f64 - e0).sum::<f64>() / t as f64).max(1.0) };
            best_last = false; if best.as_ref().map_or(true, |b| score < b.0) { best = Some((score, kids, done)); best_last = true; }
            if if c.rule >= 4 { nn } else { t } <= c.stop.max(1) { break; }
        }
        let (_, mut kids, done) = best.unwrap();
        if kids.len() == 1 && done.is_empty() && best_last { s = kids.pop().unwrap(); w.ls.copy_from(&last); continue; }
        sols.extend(done);
        return kids;
    }
}
// expansion with the fast closure: branch at the vertex with the slowest growth (logarithm of the number of new children per edge gained)
// among the `look` vertices with the fewest stars. The choice never matters for correctness: every completion contains one star of x.
// Symmetries of the present graph that fix x: a list of automorphisms that generates the group (isolated vertices stay where they are).
// Vertices are numbered from x outwards, ord[0]=x. For every k and every other possible image w of ord[k], one automorphism is searched that
// fixes ord[0..k] and takes ord[k] to w. Each one is built vertex by vertex and checked against all edges, so whatever is returned is an
// automorphism; a missing one would only leave children that are recognised as isomorphic later.
// [4.3]
fn autos(n: usize, adj: &[u64], cl: &[u64; N], x: usize) -> Vec<[u8; N]> {
    let mut ord = vec![(x, x)]; let mut seen = bit(x); let mut i = 0; while i < ord.len() { let v = ord[i].0; for u in Bits(adj[v] & !seen) { seen |= bit(u); ord.push((u, v)); } i += 1; }
    let mut out: Vec<[u8; N]> = vec![]; if (0..n).any(|v| adj[v] != 0 && seen >> v & 1 == 0) { return out; } // not connected: no symmetry used
    let mut id = [0u8; N]; for v in 0..N { id[v] = v as u8; } let l = ord.len(); let mut up = id; // up = orbits of the vertices under the automorphisms found so far
    fn top(b: &mut [u8; N], mut i: usize) -> usize { while b[i] as usize != i { b[i] = b[b[i] as usize]; i = b[i] as usize; } i }
    let mut before = seen; let mut st = [0u64; N];
    for k in (1..l).rev() {
        let (u, p) = ord[k]; before &= !bit(u); // before = ord[0..k]
        for w in Bits(adj[p] & !before & !bit(u)) {
            if cl[w] != cl[u] || top(&mut up, w) == top(&mut up, u) { continue; }
            // ord[0..k] fixed, u -> w, the rest by trying
            let mut m = id; let mut used = before; let mut done = before; let mut h = k; st[k] = bit(w); let mut work = 0;
            loop {
                work += 1; if work > 3000 { break; }
                if st[h] == 0 { if h == k { break; } h -= 1; let v = ord[h].0; used &= !bit(m[v] as usize); done &= !bit(v); continue; }
                let z = low(st[h]); st[h] &= st[h] - 1; let v = ord[h].0;
                let mut im = 0u64; for y in Bits(adj[v] & done) { im |= bit(m[y] as usize); } if adj[z] & used != im { continue; } // edges to edges, non-edges to non-edges
                m[v] = z as u8; used |= bit(z); done |= bit(v);
                if h + 1 == l { out.push(m); for v in 0..n { let (a, b) = (top(&mut up, v), top(&mut up, m[v] as usize)); if a != b { up[a.max(b)] = a.min(b) as u8; } } break; }
                h += 1; let (v2, p2) = ord[h]; let mut c = 0; for z2 in Bits(adj[m[p2] as usize] & !used) { if cl[z2] == cl[v2] { c |= bit(z2); } } st[h] = c;
            }
        }
    }
    out
}
#[inline(always)] fn tick() -> u64 { unsafe { _rdtsc() } }
// [2, 4.2 - 4.6]
fn expand5(c: &Cfg, s: St, w: &mut K5, base: &mut L5, last: &mut L5, sols: &mut Vec<Vec<u64>>, known: &dyn Fn(&[u64]) -> bool) -> Vec<St> {
    let n = c.n; let mut s = arrange(c, &s); w.quad = if c.quad != 0 { quads(&s.adj[..n]) } else { 0 }; assert!(pc(w.quad) == pc(c.quad)); w.ls.reset(&s, s.untouched(c));
    loop {
        w.left = c.k0; let tk = tick(); let v0 = close5(c, &mut s, w, None, &|_| false); w.tick[0] += tick() - tk; w.tick[3] += 1; match v0 { V::Grow => unreachable!(), V::Dead | V::Known => return vec![], V::Solved => { sols.push(s.adj[..n].to_vec()); return vec![]; } V::Open => {} }
        let unt = s.untouched(c); std::mem::swap(&mut w.ls, base);
        let mut cl0 = [0u64; N]; for v in 0..n { cl0[v] = 1 + s.deg[v] as u64; } let ch = refine(n, &s.adj[..n], &mut cl0); // symmetry classes, nothing numbered
        let shake = c.eps > 0.0 && edges(&s.adj[..n]) < c.re; let dist = |x: usize| if shake { 1.0 + c.eps * (mix(c.rs.wrapping_mul(0x9e3779b97f4a7c15) ^ ch ^ cl0[x].rotate_left(17)) as f64 / u64::MAX as f64 - 0.5) } else { 1.0 };
        let mut ord: Vec<(usize, usize)> = (0..n).filter(|&x| s.deg[x] > 0 && (s.deg[x] as usize) < c.d).map(|x| (if c.d - s.deg[x] as usize == 1 { pc(singles(&s, x, unt)) as usize } else { base.tab[x].count(S) }, x)).map(|(k, x)| (if shake { (k as f64 * dist(x) * 100.0) as usize } else { k }, x)).collect();
        assert!(!ord.is_empty(), "no touched unsaturated vertex left: the graph is disconnected"); ord.sort_unstable(); let rnd = c.rs != 0 && c.eps == 0.0 && edges(&s.adj[..n]) < c.re; if !rnd { ord.truncate(c.look.max(1)); } else { let mut q = [0u64; N]; for v in 0..n { q[v] = 1 + s.deg[v] as u64; } refine(n, &s.adj[..n], &mut q); ord.truncate(c.rk); let e = edges(&s.adj[..n]) as u64; ord.sort_by_key(|&(_, x)| mix(q[x] ^ mix(c.rs * 1000 + e))); ord.truncate(1); }
        let e0 = edges(&s.adj[..n]) as f64; let mut best: Option<(f64, Vec<St>)> = None; let mut one: Option<St> = None; let nl = ord.len();
        for (io, &(_, x)) in ord.iter().enumerate() {
            let mut kids: Vec<St> = vec![]; let mut old = 0; let mut fin = 0;
            // stars that differ by a symmetry of the state fixing x give isomorphic children: keep one of them
            let mut cl = cl0; cl[x] = mix(cl[x] ^ 0x77); refine(n, &s.adj[..n], &mut cl);
            let tc: Vec<u64> = Bits(c.all & !unt & !bit(x)).map(|v| cl[v]).collect(); let sym = s.truth.is_none() && tc.len() > 1 && distinct(&tc) < tc.len();
            let single = c.d - s.deg[x] as usize == 1;
            let list = if single { Bits(singles(&s, x, unt)).map(bit).collect() } else { base.tab[x].list() }; let mut keep: Vec<bool> = vec![]; // keep[i]: star i leads to a new state (or is the twin of such a star)
            let mut boss: Vec<usize> = (0..list.len()).collect(); // boss[i] < i: star i is the image of star boss[i] under a symmetry of the state fixing x
            if sym && c.fault == 17 { let key = |q: u64| { let mut k: Vec<u64> = Bits(q).map(|y| cl[y]).collect(); k.sort(); k }; for i in 0..list.len() { for j in 0..i { if key(list[i]) == key(list[j]) { boss[i] = boss[j]; break; } } } }
            else if sym { let au = autos(n, &s.adj[..n], &cl, x); if !au.is_empty() { let at: HashMap<u64, usize> = list.iter().enumerate().map(|(i, &q)| (q, i)).collect(); fn top(b: &mut Vec<usize>, mut i: usize) -> usize { while b[i] != i { b[i] = b[b[i]]; i = b[i]; } i }
                for m in &au { for i in 0..list.len() { let mut q = 0; for y in Bits(list[i]) { q |= bit(m[y] as usize); } if let Some(&j) = at.get(&q) { let (a, b) = (top(&mut boss, i), top(&mut boss, j)); if a < b { boss[b] = a; } else { boss[a] = b; } } } }
                for i in 0..list.len() { let t = top(&mut boss, i); boss[i] = t; } } }
            let mut given = false; let mut tried = 0usize; let mut gsum = 0.0; let mut used = false; // test mode: the hidden graph itself was found
            for &q in &list {
                let me = keep.len();
                if tried >= 8 && kids.len() > 1 { if let Some(b) = &best { let nn = kids.len() as f64; if (nn * list.len() as f64 / me as f64 + 0.1).ln() / (gsum / nn) > c.ab * b.0 { given = true; break; } } } // cannot win any more: its incomplete list is not used
                if boss[me] != me { let v = keep[boss[me]]; keep.push(v); continue; }
                tried += 1;
                let hit = s.truth.is_some() && matches_truth(&s, unt, x, q);
                let mut k = if hit { add_star(c, &s, x, q) } else { let t = St { truth: None, ..s.clone() }; add_star(c, &t, x, q) };
                if known(&k.adj[..n]) { old += 1; keep.push(false); continue; }
                w.left = c.kb; let mut new = false;
                let tk = tick(); let vk = close5(c, &mut k, w, Some(base), known); w.tick[1] += tick() - tk;
                match vk { V::Grow => unreachable!(), V::Dead => {} V::Known => old += 1, V::Solved => { fin += 1; sols.push(k.adj[..n].to_vec()); if hit { used = true; } }
                    V::Open => { new = true; gsum += edges(&k.adj[..n]) as f64 - e0; kids.push(k); if kids.len() == 1 { std::mem::swap(&mut w.ls, last); } } }
                keep.push(new);
            }
            if given { while keep.len() < list.len() { keep.push(c.fault != 16); } }
            if used { s.truth = None; }
            let nn = kids.len(); if nn == 0 { return vec![]; } // all completions are finished graphs or belong to stored states
            if nn == 1 && old == 0 && fin == 0 { one = kids.pop(); break; }
            if !given {
            let gain = kids.iter().map(|k| edges(&k.adj[..n]) as f64 - e0).sum::<f64>() / nn as f64; let score = (nn as f64 + 0.1).ln() / gain * dist(x);
            if best.as_ref().map_or(true, |b| score < b.0) { best = Some((score, kids)); }
            if nn == 1 || best.as_ref().unwrap().0 < c.lt { break; }
            }
            // Completions with another star at x than the kept ones do not exist, are finished graphs already noted, or belong to stored states:
            // the next look-ahead vertices only have to care for completions with a kept star at x.
            if c.red && io + 1 < nl && keep.iter().any(|k| !k) {
                if single { for (i, &q) in list.iter().enumerate() { if !keep[i] { for t in Bits(if q & unt != 0 { s.cand[x] & unt } else { q }) { s.drop_c(x, t); } } } }
                else { for (i, &q) in list.iter().enumerate() { if !keep[i] || (c.fault == 21 && i == 0) { base.tab[x].drop_star(q); } } base.tab[x].tidy(); }
            }
        }
        if let Some(k) = one { s = k; std::mem::swap(&mut w.ls, last); continue; } // a single child: go on with it, its tables are still there
        return best.unwrap().1;
    }
}
fn edges(a: &[u64]) -> usize { a.iter().map(|x| pc(*x) as usize).sum::<usize>() / 2 }

// ---------- states waiting for expansion ----------
// All states with e edges in one shard. A state is just its graph: for every vertex the number of its higher neighbours (3 bits) and these (6 bits each).
const BL: usize = 512; // states per block
struct Level { n: usize, e: usize, w: usize, g: Vec<Vec<u8>>, hs: Vec<u64>, tab: Vec<u32> } // tab: open addressing, holds state numbers, u32::MAX = empty
fn width(n: usize, e: usize) -> usize { (3 * n + 6 * e + 7) / 8 }
fn pack(n: usize, adj: &[u64], out: &mut Vec<u8>) {
    let (mut acc, mut k) = (0u32, 0u32); let mut put = |x: u32, b: u32| { acc |= x << k; k += b; if k >= 8 { out.push(acc as u8); acc >>= 8; k -= 8; } };
    for x in 0..n { let u = adj[x] & !(bit(x) | (bit(x) - 1)); put(pc(u), 3); for y in Bits(u) { put(y as u32, 6); } }
    if k > 0 { out.push(acc as u8); }
}
fn unpack(n: usize, b: &[u8]) -> [u64; N] {
    let mut a = [0u64; N]; let (mut acc, mut k, mut p) = (0u32, 0u32, 0); let mut get = |c: u32| { if k < c { acc |= (b[p] as u32) << k; p += 1; k += 8; } let x = acc & ((1 << c) - 1); acc >>= c; k -= c; x };
    for x in 0..n { for _ in 0..get(3) { let y = get(6) as usize; a[x] |= bit(y); a[y] |= bit(x); } } a
}
impl Level {
    fn new(n: usize, e: usize) -> Level { Level { n, e, w: width(n, e), g: vec![], hs: vec![], tab: vec![u32::MAX; 16] } }
    fn state(&self, i: usize) -> &[u8] { let k = i % BL * self.w; &self.g[i / BL][k..k + self.w] }
    fn push(&mut self, bytes: &[u8], hash: u64) {
        assert!(bytes.len() == self.w && self.hs.len() < u32::MAX as usize - 1);
        if (self.hs.len() + 1) * 4 > self.tab.len() * 3 { let m = self.tab.len() * 2; self.tab = vec![u32::MAX; m]; for i in 0..self.hs.len() { self.enter(i); } }
        if self.hs.len() % BL == 0 { self.g.push(Vec::with_capacity(BL * self.w)); } self.g.last_mut().unwrap().extend_from_slice(bytes);
        if self.hs.len() == self.hs.capacity() { let r = self.hs.len() / 4 + 16; self.hs.reserve_exact(r); } self.hs.push(hash); let i = self.hs.len() - 1; self.enter(i);
    }
    fn enter(&mut self, i: usize) { let m = self.tab.len() - 1; let mut p = self.hs[i] as usize & m; while self.tab[p] != u32::MAX { p = (p + 1) & m; } self.tab[p] = i as u32; }
    // numbers of the states with this hash
    fn same(&self, hash: u64) -> impl Iterator<Item = usize> + '_ { let m = self.tab.len() - 1; let mut p = hash as usize & m; std::iter::from_fn(move || loop { let i = self.tab[p]; if i == u32::MAX { return None; } p = (p + 1) & m; if self.hs[i as usize] == hash { return Some(i as usize); } }) }
    // [4.2]
    fn has(&self, n: usize, adj: &[u64], col: &([u64; N], u64), budget: i64) -> bool {
        for i in self.same(col.1) { let b = unpack(n, self.state(i)); let (cb, _) = colour0(n, &b[..n]); let mut bu = budget; if iso(n, adj, &col.0, &b[..n], &cb, &mut bu) == Some(true) { return true; } }
        false
    }
    // false if an isomorphic state is already here (shown by an explicit relabelling)
    // [4.1]
    fn insert(&mut self, n: usize, adj: &[u64], col: &([u64; N], u64), budget: i64, unsure: &mut u64) -> bool {
        for i in self.same(col.1) {
            let b = unpack(n, self.state(i)); let (cb, _) = colour0(n, &b[..n]); let mut bu = budget;
            match iso(n, adj, &col.0, &b[..n], &cb, &mut bu) { Some(true) => return false, None => *unsure += 1, _ => {} }
        }
        let mut v = Vec::with_capacity(self.w); pack(n, adj, &mut v); assert!(unpack(n, &v)[..n] == adj[..n]); self.push(&v, col.1);
        true
    }
}
const SH: usize = 64;
type Shards = Vec<Mutex<BTreeMap<usize, Level>>>;
fn weak_hash(n: usize, adj: &[u64]) -> u64 { let mut h = 0u64; for v in 0..n { let mut q = 0u64; for y in Bits(adj[v]) { q = q.wrapping_add(mix(pc(adj[y]) as u64 + 7)); } h = h.wrapping_add(mix(q ^ pc(adj[v]) as u64)); } h }
// [4.1]
fn put(n: usize, sh: &Shards, adj: &[u64], budget: i64, fault: u32) -> (bool, u64) {
    let e = edges(&adj[..n]); let mut u = 0;
    if fault == 3 { // deliberate fault: merge states that only agree in the degrees of vertices and their neighbours
        let h = weak_hash(n, adj); let mut m = sh[h as usize % SH].lock().unwrap(); let l = m.entry(e).or_insert_with(|| Level::new(n, e)); if l.same(h).next().is_some() { return (false, 0); }
        let mut v = vec![]; pack(n, adj, &mut v); l.push(&v, h); return (true, 0);
    }
    let col = colour0(n, &adj[..n]); let mut m = sh[(col.1 >> 40) as usize % SH].lock().unwrap(); let l = m.entry(e).or_insert_with(|| Level::new(n, e));
    let r = l.insert(n, &adj[..n], &col, budget, &mut u); (r, u)
}

// deliberate fault 18: is a state stored that agrees in the degrees of vertices and their neighbours?
fn weak_known(n: usize, sh: &Shards, adj: &[u64]) -> bool { let (e, h) = (edges(adj), weak_hash(n, adj)); sh.iter().any(|m| m.lock().unwrap().get(&e).map_or(false, |l| (0..l.hs.len()).any(|i| weak_hash(n, &unpack(n, l.state(i))[..n]) == h))) }
// is an isomorphic state stored already?
// [4.2]
fn is_known(n: usize, sh: &Shards, adj: &[u64]) -> bool {
    let e = edges(adj); let col = colour0(n, adj); let m = sh[(col.1 >> 40) as usize % SH].lock().unwrap();
    match m.get(&e) { Some(l) => l.has(n, adj, &col, 3000), None => false }
}
#[derive(Default, Clone)]
struct Out { sols: Vec<Vec<u64>>, classes: u64, closures: u64, secs: f64, cpu: f64, unsure: u64, kids: u64, complete: bool }
// everything needed to go on after an interruption: counters, solutions, the rest of the present level, all later levels
fn save(path: &str, key: &str, o: &Out, n: usize, e: usize, cur: &[Vec<u8>], sh: &Shards) {
    let tmp = format!("{}.tmp", path);
    { let mut f = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp).unwrap());
      let w64 = |f: &mut std::io::BufWriter<std::fs::File>, x: u64| f.write_all(&x.to_le_bytes()).unwrap();
      w64(&mut f, 0x7374617263683032); w64(&mut f, key.len() as u64); f.write_all(key.as_bytes()).unwrap();
      for x in [o.classes, o.closures, o.secs.to_bits(), o.cpu.to_bits(), o.unsure, o.kids, o.sols.len() as u64] { w64(&mut f, x); }
      for a in &o.sols { for v in 0..n { w64(&mut f, a[v]); } }
      w64(&mut f, e as u64); w64(&mut f, bytes(cur) as u64); for b in cur { f.write_all(b).unwrap(); }
      for s in sh { let m = s.lock().unwrap(); for l in m.values() { w64(&mut f, l.e as u64); w64(&mut f, l.hs.len() as u64); for h in &l.hs { w64(&mut f, *h); } for b in &l.g { f.write_all(b).unwrap(); } } }
      w64(&mut f, u64::MAX); f.flush().unwrap(); f.get_ref().sync_all().unwrap(); }
    std::fs::rename(&tmp, path).unwrap();
}
fn bytes(cur: &[Vec<u8>]) -> usize { cur.iter().map(|b| b.len()).sum() }
fn load(path: &str, key: &str, n: usize, fault: u32) -> Option<(Out, usize, Vec<Vec<u8>>, Shards)> {
    let d = std::fs::read(path).ok()?; let mut p = 0; let r64 = |p: &mut usize| { let x = u64::from_le_bytes(d[*p..*p + 8].try_into().unwrap()); *p += 8; x };
    assert!(r64(&mut p) == 0x7374617263683032, "not a checkpoint"); let k = r64(&mut p) as usize; let ks = String::from_utf8(d[p..p + k].to_vec()).unwrap(); p += k; assert!(ks == key, "checkpoint of another run: {} / {}", ks, key);
    let mut o = Out::default(); o.classes = r64(&mut p); o.closures = r64(&mut p); o.secs = f64::from_bits(r64(&mut p)); o.cpu = f64::from_bits(r64(&mut p)); o.unsure = r64(&mut p); o.kids = r64(&mut p); let q = r64(&mut p);
    for _ in 0..q { o.sols.push((0..n).map(|_| r64(&mut p)).collect()); }
    let e = r64(&mut p) as usize; let l = r64(&mut p) as usize; let cur: Vec<Vec<u8>> = if l == 0 { vec![] } else { d[p..p + l].chunks(BL * width(n, e)).map(|b| b.to_vec()).collect() }; p += l;
    let sh: Shards = (0..SH).map(|_| Mutex::new(BTreeMap::new())).collect();
    loop {
        let e = r64(&mut p); if e == u64::MAX { break; } let e = e as usize; let w = width(n, e); let m = r64(&mut p) as usize; let hs: Vec<u64> = (0..m).map(|_| r64(&mut p)).collect();
        for i in 0..m { let b = &d[p + i * w..p + (i + 1) * w]; let k = if fault == 3 { hs[i] as usize } else { (hs[i] >> 40) as usize } % SH; sh[k].lock().unwrap().entry(e).or_insert_with(|| Level::new(n, e)).push(b, hs[i]); }
        p += m * w;
    }
    Some((o, e, cur, sh))
}
struct Run<'a> { threads: usize, verbose: bool, maxcls: u64, ck: &'a str, every: f64, chunk: usize, stop_after: u64 }
// [2]
fn search(cs: &Case, r: &Run) -> Out {
    let c = &cs.cfg; let n = c.n; let t0 = Instant::now(); let cp0 = cpu(); let verbose = r.verbose;
    let key = format!("{} {} {:?}", cs.name, cs.start.len(), c);
    if verbose { println!("settings: case {} with {} start graph(s), {:?}", cs.name, cs.start.len(), c); }
    let mut o = Out::default(); let mut sh: Shards = (0..SH).map(|_| Mutex::new(BTreeMap::new())).collect(); let mut cur: Vec<Vec<u8>> = vec![]; let mut e = 0;
    let old = if r.ck.is_empty() { None } else { load(r.ck, &key, n, c.fault) };
    match old {
        Some((a, b, d, f)) => { o = a; e = b; cur = d; sh = f; println!("RESUME {} at {} edges: classes={} waiting here {} solutions so far {}", cs.name, e, o.classes, if e > 0 { bytes(&cur) / width(n, e) } else { 0 }, o.sols.len()); std::io::stdout().flush().ok(); }
        None => for a in &cs.start { let (_, u) = put(n, &sh, a, 100000, 0); o.unsure += u; }
    }
    let (secs0, cpu0) = (o.secs, o.cpu);
    let sols: Mutex<Pool> = Mutex::new(Pool::default()); for a in &o.sols { sols.lock().unwrap().insert(n, a, i64::MAX); }
    let (cls, clo, uns, kid) = (AtomicU64::new(o.classes), AtomicU64::new(o.closures), AtomicU64::new(o.unsure), AtomicU64::new(o.kids));
    let mut last = Instant::now(); let mut complete = true; let mut fresh = 0u64;
    'levels: loop {
        if cur.is_empty() {
            // next level: the smallest number of edges among all shards
            let m = sh.iter().filter_map(|s| s.lock().unwrap().keys().next().cloned()).min();
            e = match m { Some(e) => e, None => break };
            for s in &sh { if let Some(l) = s.lock().unwrap().remove(&e) { cur.extend(l.g); } }
            if verbose { let w: usize = sh.iter().map(|s| s.lock().unwrap().values().map(|l| l.hs.len()).sum::<usize>()).sum(); println!("  {} edges={} states={} waiting={} classes={} closures={} t={:.0}s cpu={:.0}s", cs.name, e, bytes(&cur) / width(n, e), w, cls.load(Ordering::Relaxed), clo.load(Ordering::Relaxed), secs0 + t0.elapsed().as_secs_f64(), cpu0 + cpu() - cp0); std::io::stdout().flush().ok(); }
        }
        let w = width(n, e); let tot = bytes(&cur) / w; let m = tot.min(r.chunk);
        if cls.load(Ordering::Relaxed) + m as u64 > r.maxcls { complete = false; break 'levels; }
        let mut ps: Vec<Vec<u8>> = vec![]; let mut have = 0; while have < m * w { let mut b = cur.pop().unwrap(); let q = (b.len() + have).saturating_sub(m * w); let t = b.split_off(q); have += t.len(); ps.push(t); if q > 0 { cur.push(b); } }
        // the last m states in their order, however they are cut into blocks: an interrupted run goes on exactly like an uninterrupted one
        ps.reverse(); let part = ps.concat(); let next = AtomicUsize::new(0);
        std::thread::scope(|sc| { for _ in 0..r.threads.min(m) { sc.spawn(|| {
            let mut wk = Work::new(); let mut k5 = K5::new(); let (mut l1, mut l2) = (L5::new(), L5::new()); let fast = !c.slow;
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed); if i >= m { break; }
                let s = St::from_adj(c, &unpack(n, &part[i * w..(i + 1) * w])[..n]); let mut fin = vec![];
                let kids = if fast { let tk = tick(); let q = expand5(c, s, &mut k5, &mut l1, &mut l2, &mut fin, &|a| is_known(n, &sh, a) || (c.fault == 18 && weak_known(n, &sh, a))); k5.tick[2] += tick() - tk; q } else { expand(c, s, &mut wk, &mut fin, &|a| is_known(n, &sh, a)) };
                cls.fetch_add(1, Ordering::Relaxed); kid.fetch_add(kids.len() as u64, Ordering::Relaxed);
                if !fin.is_empty() { let mut p = sols.lock().unwrap(); for a in &fin { if !bfs_ok(n, c.d, a) { panic!("engine reported a non-solution"); } if p.insert(n, a, i64::MAX) && n >= 42 { println!("SOLUTION {} {} {:?}", n, c.d, a); } } }
                for k in kids { assert!(edges(&k.adj[..n]) > e); let (_, u) = put(n, &sh, &k.adj, 3000, c.fault); if u > 0 { uns.fetch_add(u, Ordering::Relaxed); } }
            }
            clo.fetch_add(wk.closures + k5.closures, Ordering::Relaxed); for (i, v) in [k5.closures, k5.passes, k5.sweeps, k5.rounds, k5.stars].iter().enumerate() { KST[i].fetch_add(*v, Ordering::Relaxed); } for i in 0..8 { KST[8 + i].fetch_add(k5.why[i], Ordering::Relaxed); } for i in 0..4 { KST[16 + i].fetch_add(k5.tick[i], Ordering::Relaxed); }
        }); } });
        fresh += m as u64;
        let ends = r.stop_after > 0 && fresh >= r.stop_after; // test option: stop as if the computer had been switched off
        if !r.ck.is_empty() && (last.elapsed().as_secs_f64() > r.every || ends) {
            { let p = sols.lock().unwrap(); o.sols = (0..p.len(n)).map(|i| p.get(n, i).to_vec()).collect(); }
            o.classes = cls.load(Ordering::Relaxed); o.closures = clo.load(Ordering::Relaxed); o.unsure = uns.load(Ordering::Relaxed); o.kids = kid.load(Ordering::Relaxed); o.secs = secs0 + t0.elapsed().as_secs_f64(); o.cpu = cpu0 + cpu() - cp0;
            save(r.ck, &key, &o, n, e, &cur, &sh); last = Instant::now();
            if verbose { println!("    checkpoint: edges={} left here {} of {} classes={} t={:.0}s cpu={:.0}s", e, bytes(&cur) / w, tot, o.classes, o.secs, o.cpu); std::io::stdout().flush().ok(); }
        }
        if ends { complete = false; break; }
    }
    let p = sols.into_inner().unwrap();
    if verbose { println!("  children kept by the closure {}, different ones {}", kid.load(Ordering::Relaxed), cls.load(Ordering::Relaxed) - cs.start.len() as u64); }
    Out { sols: (0..p.len(n)).map(|i| p.get(n, i).to_vec()).collect(), classes: cls.load(Ordering::Relaxed), closures: clo.load(Ordering::Relaxed), secs: secs0 + t0.elapsed().as_secs_f64(), cpu: cpu0 + cpu() - cp0, unsure: uns.load(Ordering::Relaxed), kids: kid.load(Ordering::Relaxed), complete }
}

fn arg<T: std::str::FromStr>(a: &[String], k: &str, def: T) -> T { let p = format!("{}=", k); a.iter().find(|s| s.starts_with(&p)).and_then(|s| s[p.len()..].parse().ok()).unwrap_or(def) }
fn cmd_run(a: &[String]) {
    // run n d [case=..] [threads=1] [look=1] [fault=0] [max=classes] [quiet=0] [ck=folder for checkpoints] [show=1: print the graphs]
    let n: usize = a[0].parse().unwrap(); let d: usize = a[1].parse().unwrap();
    let only: String = arg(a, "case", String::new()); let th: usize = arg(a, "threads", 1); let look: usize = arg(a, "look", 2); let fault: u32 = arg(a, "fault", 0); let exact: usize = arg(a, "exact", 9000); let mx: u64 = arg(a, "max", u64::MAX); let quiet: u32 = arg(a, "quiet", 0);
    let t0 = Instant::now(); let mut tot = 0; let mut cl = 0; let mut by = vec![]; let mut comp = true; let mut uns = 0;
    SPLIT.store(arg(a, "split", 0u64), Ordering::Relaxed);
    for mut cs in cases(n, d) {
        if only.is_empty() && cs.name == "c4" { continue; } // the same graphs as q1, v2, d1, d2, d3 together; only on request
        if !only.is_empty() && !only.split(',').any(|x| x == cs.name || cs.name.starts_with(&format!("{}s", x)) || cs.name.starts_with(&format!("{}[", x))) { continue; }
        cs.cfg.look = look; cs.cfg.xkid = arg(a, "xkid", 9000); cs.cfg.rule = arg(a, "rule", 0); cs.cfg.stop = arg(a, "stop", 1); cs.cfg.fault = fault; cs.cfg.exact = exact; cs.cfg.batch = arg(a, "batch", 300); cs.cfg.look2 = arg(a, "look2", 0); cs.cfg.dd = arg(a, "dd", 1u32) >= 1; cs.cfg.dd2 = arg(a, "dd", 0u32) >= 2; cs.cfg.strict = arg(a, "strict", 0u32) == 1; cs.cfg.wm = arg(a, "wm", if cs.name.starts_with("p2") { 5u32 } else { 11 }); cs.cfg.kb = arg(a, "kb", 1000u64); cs.cfg.lt = arg(a, "lt", 0f64); cs.cfg.k0 = arg(a, "k0", 3000u64); cs.cfg.rs = arg(a, "rs", 0u64); cs.cfg.eps = arg(a, "eps", 0f64); cs.cfg.re = arg(a, "re", 0usize); cs.cfg.rk = arg(a, "rk", 5usize); cs.cfg.ab = arg(a, "ab", 1.1f64); cs.cfg.red = arg(a, "red", 1u32) == 1; cs.cfg.ws = arg(a, "ws", 0u64); cs.cfg.nodd = arg(a, "nodd", 0u32) == 1; cs.cfg.lookh = arg(a, "lookh", 0); cs.cfg.maxh = arg(a, "maxh", 3); cs.cfg.slow = arg(a, "slow", 0u32) == 1;
        if fault == 6 && cs.start.len() > 1 { cs.start.pop(); }
        if fault == 1 { cs.cfg.f -= 1; }
        if fault == 19 && cs.cfg.qm > 0 { cs.cfg.qm += 1; }
        let ck: String = arg(a, "ck", String::new()); let ck = if ck.is_empty() { ck } else { format!("{}/n{}_{}.ck", ck, n, cs.name) };
        let o = search(&cs, &Run { threads: th, verbose: quiet == 0, maxcls: mx, ck: &ck, every: arg(a, "every", 300.0), chunk: arg(a, "chunk", 20000), stop_after: arg(a, "stopafter", 0) });
        if arg(a, "show", 0u32) == 1 { for (i, g) in o.sols.iter().enumerate() { let (gi, pm, _) = facts(n, g); println!("GRAPH {} of {}: n={} d={} girth {} most pentagons at a vertex {}", i + 1, o.sols.len(), n, d, if gi == 6 { ">=6".to_string() } else { gi.to_string() }, pm); for v in 0..n { println!("  {}: {:?}", v, Bits(g[v]).collect::<Vec<_>>()); } } }
        println!("CASE n={} d={} {}: starts={} classes={} closures={} solutions={} unsure={} complete={} time={:.1}s cpu={:.1}s", n, d, cs.name, cs.start.len(), o.classes, o.closures, o.sols.len(), o.unsure, o.complete, o.secs, o.cpu);
        if !o.sols.is_empty() { by.push(format!("{}:{}", cs.name, o.sols.len())); }
        tot += o.sols.len(); cl += o.classes; comp &= o.complete; uns += o.unsure;
    }
    { let q = |i: usize| KST[i].load(Ordering::Relaxed) as f64; if q(0) > 0.0 { let t = q(18).max(1.0); println!("STAT time: own closure of the states {:.1}% ({:.0} kcycles each), children {:.1}% ({:.0}), rest {:.1}%", q(16) / t * 100.0, q(16) / q(19) / 1e3, q(17) / t * 100.0, q(17) / (q(0) - q(19)) / 1e3, (t - q(16) - q(17)) / t * 100.0); println!("STAT closures {} ({:.0} us each): passes {:.2}, reaching the tables {:.2}, rounds {:.2}, stars tested {:.0}; dead by {:?}", q(0), cpu() * 1e6 / q(0), q(1) / q(0), q(2) / q(0), q(3) / q(0), q(4) / q(0), (8..16).map(|i| (q(i) / q(0) * 1000.0).round() / 1000.0).collect::<Vec<_>>()); } }
    println!("RESULT n={} d={} graphs={} by_case=[{}] classes={} unsure={} complete={} time={:.1}s cpu={:.1}s", n, d, tot, by.join(" "), cl, uns, comp, t0.elapsed().as_secs_f64(), cpu());
}

// ---------- tests ----------
struct Rng(u64);
impl Rng { fn next(&mut self) -> u64 { self.0 = self.0.wrapping_add(0x9e3779b97f4a7c15); mix(self.0) } fn below(&mut self, k: usize) -> usize { (self.next() % k as u64) as usize } }
struct Known { n: usize, d: usize, a: Vec<u64> }
fn read_known(files: &str) -> Vec<Known> {
    let mut v = vec![];
    for f in files.split(',') { for l in std::fs::read_to_string(f).unwrap().lines() {
        let t: Vec<u64> = l.split_whitespace().map(|x| x.parse().unwrap()).collect(); if t.len() < 2 { continue; }
        let (n, d) = (t[0] as usize, t[1] as usize); let a = t[2..].to_vec(); assert!(a.len() == n && bfs_ok(n, d, &a), "bad line in {}", f);
        v.push(Known { n, d, a });
    } }
    v
}
// general facts about a finished graph, counted naively
fn facts(n: usize, a: &[u64]) -> (u8, usize, Vec<usize>) {
    let mut tri = false; let mut quad = false; let mut p = vec![0usize; n];
    for x in 0..n { for y in Bits(a[x]) { if a[x] & a[y] != 0 { tri = true; } } for y in 0..x { if pc(a[x] & a[y]) > 1 { quad = true; } } }
    for v in 0..n { for b in Bits(a[v]) { for c in Bits(a[b]) { if c == v { continue; } for d in Bits(a[c]) { if d == b || d == v { continue; } for e in Bits(a[d] & a[v]) { if e != b && e != c && e < b { p[v] += 1; } } } } } }
    let m = *p.iter().max().unwrap();
    (if tri { 3 } else if quad { 4 } else if m > 0 { 5 } else { 6 }, m, p)
}
fn relabel(n: usize, a: &[u64], p: &[usize]) -> Vec<u64> { let mut b = vec![0u64; n]; for v in 0..n { let mut s = 0; for y in Bits(a[v]) { s |= bit(p[y]); } b[p[v]] = s; } b }
fn shuffled(n: usize, r: &mut Rng) -> Vec<usize> { let mut p: Vec<usize> = (0..n).collect(); for i in (1..n).rev() { p.swap(i, r.below(i + 1)); } p }
// all 4-cycles as vertex sets, listed one by one; case of a triangle-free graph by their number and distance
fn quad_case(n: usize, a: &[u64]) -> (&'static str, u64) {
    let e = |x: usize, y: usize| a[x] >> y & 1 == 1; let mut q: Vec<u64> = vec![];
    for x in 0..n { for y in 0..n { if !e(x, y) { continue; } for z in 0..n { if z == x || !e(y, z) { continue; } if e(x, z) { return ("c3", 0); } for t in 0..n { if t != x && t != y && e(z, t) && e(t, x) { let s = 1u64 << x | 1 << y | 1 << z | 1 << t; if !q.contains(&s) { q.push(s); } } } } } }
    if q.is_empty() { return ("p", 0); } if q.len() == 1 { return ("q1", q[0]); }
    let mut best = 9; for i in 0..q.len() { for j in 0..i { if q[i] & q[j] != 0 { return ("v2", 0); } let mut b = q[i]; let mut k = 0; while b & q[j] == 0 { let mut c = b; for v in 0..n { if b >> v & 1 == 1 { c |= a[v]; } } b = c; k += 1; } best = best.min(k); } }
    (["", "d1", "d2", "d3"][best], 0)
}
// the settings of the case that a graph belongs to
fn cfg_of(k: &Known, g: u8, m: usize) -> Cfg { let mut c = cfg_for(k, g, m); let (w, q) = quad_case(k.n, &k.a); match w { "q1" => { c.girth = 5; c.kmax = 255; c.quad = q; } "d1" => c.qm = 1, "d2" => c.qm = 2, "d3" => c.qm = 3, _ => {} } c }
fn cfg_for(k: &Known, g: u8, m: usize) -> Cfg { let mut c = base_cfg(k.n, k.d); c.girth = g; c.kmax = if g == 5 { m as u8 } else { 255 }; c }
// part of a hidden graph: random edges, or everything around some vertices, or a ball
fn part(n: usize, a: &[u64], r: &mut Rng) -> Vec<u64> {
    let mut e = vec![0u64; n];
    match r.below(3) {
        0 => { let q = r.below(1000); for x in 0..n { for y in Bits(a[x]) { if y < x && r.below(1000) < q { edge(&mut e, x, y); } } } }
        1 => { let k = 1 + r.below(n); for _ in 0..k { let x = r.below(n); for y in Bits(a[x]) { edge(&mut e, x, y); } } }
        _ => { let x = r.below(n); let mut b = bit(x); for _ in 0..1 + r.below(2) { let mut q = b; for v in Bits(b) { for y in Bits(a[v]) { edge(&mut e, v, y); q |= bit(y); } } b = q; }
               let q = r.below(700); for x in 0..n { for y in Bits(a[x]) { if y < x && r.below(1000) < q { edge(&mut e, x, y); } } } }
    }
    e
}
fn with_truth(c: &Cfg, e: &[u64], a: &[u64]) -> St { let mut s = St::from_adj(c, e); let mut t = [0u64; N]; t[..c.n].copy_from_slice(a); s.truth = Some(Box::new(t)); s }
fn why(e: Box<dyn std::any::Any + Send>) -> String { if let Some(s) = e.downcast_ref::<String>() { s.clone() } else if let Some(s) = e.downcast_ref::<&str>() { s.to_string() } else { "?".into() } }
// descent along the hidden graph: every closure and every expansion must keep it
fn descend(c: &Cfg, mut s: St, w: &mut Work) -> (usize, usize) {
    let mut depth = 0;
    loop {
        let mut fin = vec![]; let kids = expand(c, s, w, &mut fin, &|_| false); depth += 1;
        let mut nx = None; for k in kids { if k.truth.is_some() { nx = Some(k); } }
        match nx { Some(k) => s = k, None => {
            if fin.is_empty() { panic!("TESTFAIL hidden graph lost in an expansion"); }
            return (depth, fin.len());
        } }
    }
}
// test files secs seed [fault=] [threads=] : truth-tracked closures and descents, and the counting formulas against a plain count
fn cmd_test(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let fault: u32 = arg(a, "fault", 0); let th: usize = arg(a, "threads", 1); let dmin: usize = arg(a, "nmin", 0);
    if arg(a, "quiet", 0) == 1 || fault > 0 { std::panic::set_hook(Box::new(|_| {})); }
    let info: Vec<(u8, usize, Vec<usize>)> = known.iter().map(|k| facts(k.n, &k.a)).collect();
    let mut by = BTreeMap::new(); for (k, i) in known.iter().zip(&info) { *by.entry((k.d, k.n, i.0)).or_insert(0) += 1; }
    println!("known graphs {} by (degree, order, girth capped at 6): {:?}", known.len(), by);
    let t0 = Instant::now();
    let tot: [AtomicU64; 8] = Default::default(); let fails: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
    std::thread::scope(|sc| { for t in 0..th { let (known, info, tot, fails) = (&known, &info, &tot, &fails); sc.spawn(move || {
        let mut r = Rng(seed.wrapping_mul(1000003).wrapping_add(t as u64)); let mut w = Work::new(); let mut round = 0u64;
        let ids: Vec<usize> = (0..known.len()).filter(|&i| known[i].n >= dmin).collect();
        while t0.elapsed().as_secs_f64() < secs {
            let i = ids[r.below(ids.len())]; let k = &known[i]; let (g, m, _) = &info[i]; let b = relabel(k.n, &k.a, &shuffled(k.n, &mut r)); let e = part(k.n, &b, &mut r);
            let mut c = cfg_for(k, *g, *m); if *g == 4 { let z = cfg_of(k, *g, *m); c.qm = z.qm; } c.fault = fault; if fault == 1 { let mut x = Work::new(); x.load(&c, &St::from_adj(&c, &b)); let mut t = [0u64; N]; x.eval(&c, &mut t); c.f = x.tr[..k.n].iter().max().unwrap() - 1; }
            // options that change which rules run, never what is found
            c.look = 1 + r.below(4); c.exact = [0, 20, 400, 100000][r.below(4)]; c.batch = [1, 50, 300, 100000][r.below(4)]; c.xkid = [0, 100, 9000][r.below(3)]; c.rule = r.below(2) as u32; c.stop = 1 + r.below(3); c.slow = r.below(8) == 0;
            round += 1;
            // a girth-5 graph also obeys the weaker case settings
            if *g >= 5 && r.below(6) == 0 { c.girth = 3 + r.below(3) as u8; c.kmax = 255; }
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                let mut s = with_truth(&c, &e, &b); let u = s.untouched(&c); w.ls.reset(&s, u);
                if round % 4 != 0 { close(&c, &mut s, &mut w, None); tot[0].fetch_add(1, Ordering::Relaxed); }
                else {
                    // keep descents short: show more of large graphs
                    let mut e2 = e.clone(); let q = if k.n > 24 { 300 + r.below(500) } else { r.below(700) }; for x in 0..k.n { for y in Bits(b[x]) { if y < x && r.below(1000) < q { edge(&mut e2, x, y); } } }
                    let s = with_truth(&c, &e2, &b); let (dp, _) = descend(&c, s, &mut w); tot[1].fetch_add(1, Ordering::Relaxed); tot[2].fetch_add(dp as u64, Ordering::Relaxed);
                }
            }));
            if let Err(x) = res { let mut m = why(x); if !m.starts_with("TESTFAIL") { m = format!("other panic: {}", m); } let m: String = m.chars().filter(|z| !z.is_ascii_digit()).collect(); *fails.lock().unwrap().entry(m).or_insert(0) += 1; w = Work::new(); }
            formula_test(&c, &e, &mut w, &mut r, tot, fails); // counting formulas on the shown part
        }
        tot[7].fetch_add(w.closures, Ordering::Relaxed);
    }); } });
    let q = |i: usize| tot[i].load(Ordering::Relaxed); let f = fails.into_inner().unwrap(); let nf: u64 = f.values().sum();
    println!("TEST seed={} fault={}: single closures {}, descents {} ({} expansions), closures in all {}, formula checks: edges {} stars {} (admissible {}, too kindly accepted {}), FAILURES {} {:?} time={:.0}s", seed, fault, q(0), q(1), q(2), q(7), q(3), q(4), q(5), q(6), nf, f, t0.elapsed().as_secs_f64());
}
// ---------- tests of the fast closure ----------
fn random_options(c: &mut Cfg, r: &mut Rng) {
    c.look = 1 + r.below(4); c.batch = [1, 50, 300, 100000][r.below(4)]; c.kb = [0, 50, 1000, u64::MAX >> 1][r.below(4)]; c.k0 = [0, 500, 3000, u64::MAX >> 1][r.below(4)]; c.red = r.below(4) != 0; c.ab = [0.01, 0.5, 1.1, 1e9][r.below(4)]; c.lt = [0.0, 0.0, 0.4][r.below(3)];
    c.wm = [0, 1, 2, 3, 4, 5, 6, 7, 11, 12][r.below(10)]; c.ws = if r.below(3) == 0 { r.next() } else { 0 }; c.strict = r.below(3) == 0; c.nodd = r.below(8) == 0; c.dd = true;
}
fn descend5(c: &Cfg, mut s: St, w: &mut K5, l1: &mut L5, l2: &mut L5) -> usize {
    let mut depth = 0;
    loop {
        let h = s.truth.as_ref().unwrap()[..c.n].to_vec(); let mut fin = vec![]; let kids = expand5(c, s, w, l1, l2, &mut fin, &|_| false); depth += 1;
        let mut nx = None; for k in kids { if k.truth.is_some() { nx = Some(k); } }
        match nx { Some(k) => s = k, None => { let mut p = Pool::default(); for a in &fin { p.insert(c.n, a, i64::MAX); } if p.insert(c.n, &h, i64::MAX) { panic!("TESTFAIL hidden graph lost in an expansion (k5)"); } return depth; } }
    }
}
// test5 files secs seed [fault=] [threads=] [nmin=]: closures and descents of the fast engine that follow a hidden graph; every step that would lose it panics
fn cmd_test5(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let fault: u32 = arg(a, "fault", 0); let th: usize = arg(a, "threads", 1); let dmin: usize = arg(a, "nmin", 0); let only: String = arg(a, "case", String::new());
    if arg(a, "quiet", 0) == 1 || fault > 0 { std::panic::set_hook(Box::new(|_| {})); }
    let mut use_: Vec<(usize, Cfg)> = vec![]; let mut by: BTreeMap<(usize, usize, String), usize> = BTreeMap::new();
    for (i, k) in known.iter().enumerate() { if k.n < dmin { continue; } let (g, m, _) = facts(k.n, &k.a); let c = cfg_of(k, g, m); let nm = if c.girth < 5 { quad_case(k.n, &k.a).0.to_string() } else if c.quad != 0 { "q1".to_string() } else if g >= 6 { "p0".into() } else { format!("p{}", m) }; if !only.is_empty() && nm != only { continue; } *by.entry((k.d, k.n, nm)).or_insert(0) += 1; use_.push((i, c)); }
    println!("graphs used {} by (degree, order, case): {:?}", use_.len(), by);
    let t0 = Instant::now(); let tot: [AtomicU64; 8] = Default::default(); let fails: Mutex<BTreeMap<String, u64>> = Mutex::new(BTreeMap::new());
    std::thread::scope(|sc| { for t in 0..th { let (known, use_, tot, fails) = (&known, &use_, &tot, &fails); sc.spawn(move || {
        let mut r = Rng(seed.wrapping_mul(1000003).wrapping_add(t as u64 + 77)); let (mut w, mut l1, mut l2) = (K5::new(), L5::new(), L5::new()); let mut round = 0u64;
        while t0.elapsed().as_secs_f64() < secs {
            let (i, c0) = &use_[r.below(use_.len())]; let k = &known[*i]; let b = relabel(k.n, &k.a, &shuffled(k.n, &mut r)); let mut e = part(k.n, &b, &mut r); let mut c = c0.clone(); c.fault = fault;
            if c.quad != 0 { let q = quads(&b); c.quad = q; for v in Bits(q) { for y in Bits(b[v]) { edge(&mut e, v, y); } } }
            if r.below(6) == 0 { match r.below(3) { 0 => if c.quad == 0 { c.kmax = 255; if c.girth == 6 { c.girth = 5; } }, 1 => { c.qm = 0; c.kmax = 255; c.quad = 0; c.girth = c.girth.min(4); } _ => { c.qm = 0; c.kmax = 255; c.quad = 0; c.girth = 3; } } } // a weaker case holds as well
            if fault == 1 { c.f -= 1; } random_options(&mut c, &mut r); round += 1;
            let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                if round % 4 != 0 {
                    let mut s = arrange(&c, &with_truth(&c, &e, &b)); w.quad = if c.quad != 0 { quads(&s.adj[..c.n]) } else { 0 }; w.ls.reset(&s, s.untouched(&c)); w.left = c.k0;
                    let mut v = close5(&c, &mut s, &mut w, None, &|_| false); tot[0].fetch_add(1, Ordering::Relaxed);
                    // go down along the hidden graph: a random vertex gets its true star, closed with the tables handed on
                    for _ in 0..1 + r.below(6) { if v != V::Open { break; }
                        let xs: Vec<usize> = (0..c.n).filter(|&x| s.deg[x] > 0 && (s.deg[x] as usize) < c.d).collect(); if xs.is_empty() { break; } let x = xs[r.below(xs.len())]; let unt = s.untouched(&c);
                        let want = s.truth.as_ref().unwrap()[x] & !s.adj[x]; let q = (want & !unt) | low_n(unt, pc(want & unt) as usize);
                        std::mem::swap(&mut w.ls, &mut l1); s = add_star(&c, &s, x, q); w.left = c.kb; v = close5(&c, &mut s, &mut w, Some(&l1), &|_| false); tot[1].fetch_add(1, Ordering::Relaxed); }
                    if v == V::Dead || v == V::Known { panic!("TESTFAIL verdict {:?}", v); }
                    if v == V::Solved && s.adj[..c.n] != s.truth.as_ref().unwrap()[..c.n] { panic!("TESTFAIL finished graph is not the hidden one"); }
                } else {
                    let mut e2 = e.clone(); let q = if k.n > 24 { 300 + r.below(500) } else { r.below(700) }; for x in 0..k.n { for y in Bits(b[x]) { if y < x && r.below(1000) < q { edge(&mut e2, x, y); } } }
                    if e2.iter().all(|&q| q == 0) { return; }
                    let dp = descend5(&c, with_truth(&c, &e2, &b), &mut w, &mut l1, &mut l2); tot[2].fetch_add(1, Ordering::Relaxed); tot[3].fetch_add(dp as u64, Ordering::Relaxed);
                }
            }));
            if let Err(x) = res { let mut m = why(x); if !m.starts_with("TESTFAIL") { m = format!("other panic: {}", m); } if fault == 0 && fails.lock().unwrap().values().sum::<u64>() < 5 { println!("FAILED {} round {} n={} d={} girth={} kmax={} quad={} nodd={} strict={} kb={} k0={} wm={} ws={} batch={}", m, round % 4, c.n, c.d, c.girth, c.kmax, c.quad != 0, c.nodd, c.strict, c.kb, c.k0, c.wm, c.ws, c.batch); } let m: String = m.chars().filter(|z| !z.is_ascii_digit()).collect(); *fails.lock().unwrap().entry(m).or_insert(0) += 1; w = K5::new(); l1 = L5::new(); l2 = L5::new(); }
        }
        tot[4].fetch_add(w.closures, Ordering::Relaxed);
    }); } });
    let q = |i: usize| tot[i].load(Ordering::Relaxed); let f = fails.into_inner().unwrap(); let nf: u64 = f.values().sum();
    println!("TEST5 seed={} fault={}: states closed from nothing {}, children closed with inherited tables {}, descents {} ({} expansions), closures in all {} (at least), FAILURES {} {:?} time={:.0}s", seed, fault, q(0), q(1), q(2), q(3), q(4), nf, f, t0.elapsed().as_secs_f64());
}
// Cost of new edges at x by listing walks: total r(v) after adding them; and for the walks whose first new edge leaves x: number minus newly covered vertices
fn plain_star(n: usize, g: &[u64], x: usize, q: u64) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let mut h = g.to_vec(); for y in Bits(q) { edge(&mut h, x, y); } let (rs, ps) = plain(n, &h); let mut w = vec![0; n];
    for v in 0..n {
        let mut old = vec![false; n]; old[v] = true; let mut fr = vec![v]; for _ in 0..3 { let mut nx = vec![]; for &u in &fr { for z in 0..n { if g[u] >> z & 1 == 1 && !old[z] { old[z] = true; nx.push(z); } } } fr = nx; }
        // walks v=p0,p1,.. of length <=3 in the new graph, never turning back at once
        let mut st: Vec<Vec<usize>> = vec![vec![v]]; let mut cnt = 0; let mut got = vec![false; n];
        while let Some(p) = st.pop() {
            if p.len() > 1 { let first = (1..p.len()).find(|&i| g[p[i - 1]] >> p[i] & 1 == 0); if let Some(i) = first { if p[i - 1] == x { cnt += 1; got[*p.last().unwrap()] = true; } } }
            if p.len() == 4 { continue; }
            let l = *p.last().unwrap(); for z in 0..n { if h[l] >> z & 1 == 1 && !(p.len() > 1 && p[p.len() - 2] == z) { let mut p2 = p.clone(); p2.push(z); st.push(p2); } }
        }
        w[v] = cnt - (0..n).filter(|&z| got[z] && !old[z]).count();
    }
    (rs, ps, w)
}
// form5 files secs seed [fault=]: the counting of the fast closure (single edges, whole stars, pentagons, wastes, symmetries) against plain listing of walks
// two different 4-cycles at distance < qm (0 = common vertex)? listed one by one
fn too_close(n: usize, a: &[u64], qm: u8) -> bool {
    let e = |x: usize, y: usize| a[x] >> y & 1 == 1; let mut q: Vec<u64> = vec![];
    for x in 0..n { for y in 0..n { if !e(x, y) { continue; } for z in 0..n { if z == x || !e(y, z) { continue; } for t in 0..n { if t != x && t != y && e(z, t) && e(t, x) { let s = 1u64 << x | 1 << y | 1 << z | 1 << t; if !q.contains(&s) { q.push(s); } } } } } }
    for i in 0..q.len() { for j in 0..i { let mut b = q[i]; for _ in 1..qm { let mut c = b; for v in 0..n { if b >> v & 1 == 1 { c |= a[v]; } } b = c; } if b & q[j] != 0 { return true; } } }
    false
}
// does the edge xy create a 4-cycle?
fn new_quad(n: usize, a: &[u64], x: usize, y: usize) -> bool { (0..n).any(|p| a[x] >> p & 1 == 1 && p != y && (0..n).any(|q| q != x && a[p] >> q & 1 == 1 && a[q] >> y & 1 == 1)) }
fn cmd_form5(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let fault: u32 = arg(a, "fault", 0);
    let gmin: u8 = arg(a, "gmin", 3); let gmax: u8 = arg(a, "gmax", 9); let use_: Vec<usize> = (0..known.len()).filter(|&i| { let (g, m, _) = facts(known[i].n, &known[i].a); let q = cfg_of(&known[i], g, m).girth; q >= gmin && q <= gmax }).collect();
    let t0 = Instant::now(); let mut r = Rng(seed + 5); let mut w = K5::new(); w.fault = fault; let mut bad: BTreeMap<String, u64> = BTreeMap::new(); let mut cnt = [0u64; 12];
    while t0.elapsed().as_secs_f64() < secs {
        let k = &known[use_[r.below(use_.len())]]; let (g, m, _) = facts(k.n, &k.a); let mut c = cfg_of(k, g, m); let b = relabel(k.n, &k.a, &shuffled(k.n, &mut r)); let mut e = part(k.n, &b, &mut r); c.fault = fault; let n = k.n;
        if c.quad != 0 { let q = quads(&b); c.quad = q; for v in Bits(q) { for y in Bits(b[v]) { edge(&mut e, v, y); } } }
        if c.girth < 5 { if r.below(3) == 0 { c.qm = 0; } if r.below(3) == 0 { c.girth = 3; c.qm = 0; } }
        // some edges that are not in the hidden graph, keeping the girth
        for _ in 0..r.below(8) { let (x, y) = (r.below(n), r.below(n)); if x == y || pc(e[x]) as usize >= k.d || pc(e[y]) as usize >= k.d { continue; } let mut z = bit(x); for _ in 0..3 { let mut z2 = z; for v in Bits(z) { z2 |= e[v]; } z = z2; } if r.below(3) == 0 { let mut z1 = bit(x); for _ in 0..if c.girth == 4 { 2 } else if c.girth == 3 { 1 } else { 3 } { let mut z2 = z1; for v in Bits(z1) { z2 |= e[v]; } z1 = z2; } if c.girth < 5 && z1 >> y & 1 == 0 { edge(&mut e, x, y); continue; } }
            if z >> y & 1 == 0 && !(c.girth >= 6 && { let mut z2 = z; for v in Bits(z) { z2 |= e[v]; } z2 >> y & 1 == 1 }) { edge(&mut e, x, y); } }
        if c.qm > 0 && too_close(n, &e, c.qm) { continue; } c.f = 60; let gen = c.girth < 5; let mut s = arrange(&c, &St::from_adj(&c, &e)); let gr = s.adj[..n].to_vec(); let (r0, p0) = plain(n, &gr); w.quad = if c.quad != 0 { quads(&gr) } else { 0 };
        c.f = (*r0.iter().max().unwrap() + r.below(12)) as u8; c.kmax = if c.quad != 0 || c.girth != 5 || r.below(3) == 0 { 255 } else { (*p0.iter().max().unwrap() + r.below(3)) as u8 }; c.nodd = false;
        let mut fail = |m: &str, bad: &mut BTreeMap<String, u64>| { *bad.entry(m.to_string()).or_insert(0) += 1; };
        w.eval(&c, &s); cnt[0] += 1; for v in 0..n { w.p.0[v] = w.pent(v) as u8; if w.r.0[v] as usize != r0[v] { fail("r", &mut bad); } if !gen && c.quad == 0 && w.p.0[v] as usize != p0[v] { fail("pentagons", &mut bad); } }
        let unt = s.untouched(&c); let mut touched = 0; for v in 0..n { if s.deg[v] > 0 && (s.deg[v] as usize) < c.d { touched |= bit(v); } } let pb = c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32;
        w.ds = Y0; for v in w.ls.dx.iter_mut() { *v = Y0; } let rb = ld(&w.r); let before = s.cand; if gen { w.pairs::<true>(&c, &mut s, touched, unt, rb, pb); } else { w.pairs::<false>(&c, &mut s, touched, unt, rb, pb); }
        let ok = |rs: &[usize], ps: &[usize]| rs.iter().all(|&q| q <= c.f as usize) && (!pb || ps.iter().all(|&q| q <= c.kmax as usize));
        for x in Bits(touched) { for y in Bits(before[x] & touched & above(x)) { if r.below(3) != 0 { continue; } let (rs, ps, d1) = plain_star(n, &gr, x, bit(y)); let (_, _, d2) = plain_star(n, &gr, y, bit(x)); cnt[1] += 1; // short cycles are refused whatever the count
            let mut h = gr.clone(); edge(&mut h, x, y); let short = if gen { (c.girth == 4 && gr[x] & gr[y] != 0) || (c.qm > 0 && too_close(n, &h, c.qm) && new_quad(n, &gr, x, y)) } else { w.b3[x] >> y & 1 == 1 || (c.girth >= 6 && plain(n, &h).1.iter().any(|&q| q > 0)) }; let good = !short && ok(&rs, &ps);
            if good != (s.cand[x] >> y & 1 == 1) { fail("single edge verdict", &mut bad); } if !good { continue; } cnt[2] += 1; let j = w.ix[x][y] as usize; let i = w.ix[y][x] as usize;
            for v in 0..n { if w.r.0[v] as usize + w.inc[j >> 1].0[v] as usize != rs[v] { fail("single edge total", &mut bad); break; } } for v in 0..n { if w.dir[j].0[v] as usize != d1[v] || w.dir[i].0[v] as usize != d2[v] { fail("single edge waste by direction", &mut bad); break; } }
            if pb && c.quad == 0 { for v in 0..n { if (w.p.0[v] + w.pin[j >> 1].0[v]) as usize != ps[v] { fail("single edge pentagons", &mut bad); break; } } } } }
        let near = if gen { w.near } else if c.girth >= 6 { w.b3 } else { w.b2 };
        // pairs that must not be in one star: exactly those that give a forbidden short cycle
        if gen { for x in Bits(touched) { if c.d - (s.deg[x] as usize) < 2 { continue; } let mem: Vec<usize> = Bits(s.cand[x] & touched).collect(); for _ in 0..6 { if mem.len() < 2 { break; } let (a, b) = (mem[r.below(mem.len())], mem[r.below(mem.len())]); if a == b { continue; } let mut h = gr.clone(); edge(&mut h, x, a); edge(&mut h, x, b); cnt[8] += 1;
            let tri = c.girth == 4 && gr[a] >> b & 1 == 1; let bad4 = c.qm > 0 && gr[a] & gr[b] != 0 && too_close(n, &h, c.qm); if near[a] >> b & 1 == 1 { cnt[9] += 1; if !tri && !bad4 { fail("pair refused wrongly", &mut bad); } } else if tri { fail("pair with a triangle accepted", &mut bad); } } } }
        for x in Bits(touched) { let m = c.d - s.deg[x] as usize; if m < 2 { continue; }
            for _ in 0..4 { let mut q = 0u64; let mem: Vec<usize> = Bits(s.cand[x] & touched).collect(); let ut: Vec<usize> = Bits(unt).take(3).collect(); let mut nu = 0;
                for _ in 0..30 { if pc(q) as usize == m { break; } if nu < ut.len() && r.below(4) == 0 { q |= bit(ut[nu]); nu += 1; } else if !mem.is_empty() { let y = mem[r.below(mem.len())]; if q & near[y] == 0 { q |= bit(y); } } }
                if pc(q) as usize != m { continue; } let v: Vec<usize> = Bits(q).collect(); let (rs, ps, dw) = plain_star(n, &gr, x, q); let good = ok(&rs, &ps); cnt[3] += 1; if good { cnt[4] += 1; }
                { let tb = &mut w.ls.tab[x]; tb.m = m; tb.al = q; tb.pa = R0; for &y in &v { tb.z[y] = R0; } if m == 2 { *tb.pm(v[0]) = bit(v[1]); *tb.pm(v[1]) = bit(v[0]); } else { for (i, j, l) in [(0, 1, 2), (0, 2, 1), (1, 2, 0)] { *tb.wm(v[i], v[j]) = bit(v[l]); *tb.wm(v[j], v[i]) = bit(v[l]); } tb.unite::<7>(); } }
                w.ds = Y0; w.ls.dx[x] = Y0; let gone = if gen { w.exact::<7, true>(&c, x, unt, pb) } else { w.exact::<7, false>(&c, x, unt, pb) }; let kept = w.ls.tab[x].al != 0;
                if kept != good || gone == kept { fail(if good { "star refused wrongly" } else { "star accepted wrongly" }, &mut bad); } if !good || !kept { w.ls.dx[x] = Y0; continue; }
                if w.mxo[x] as usize != rs[x] || (0..n).any(|v| v != x && (w.mx[x].0[v] as usize) != rs[v] && { cnt[5] += 1; true }) { // the total may still contain the ends reached through all three edges
                    let three = m == 3 && (0..n).all(|u| { let t = w.mx[x].0[u] as usize; u == x || t == rs[u] || (t == rs[u] + 1 && v.iter().all(|&y| w.b2[y] >> u & 1 == 1) && w.b3[x] >> u & 1 == 0) }); if w.mxo[x] as usize != rs[x] || !three { fail("star total", &mut bad); } }
                let even = !gen || (v.iter().all(|&a| w.b3[x] >> a & 1 == 0) && v.iter().all(|&a| v.iter().all(|&b| a == b || w.b2[a] >> b & 1 == 0))); if even { cnt[10] += 1; } // otherwise only a lower bound
                if (0..n).any(|v| if even { w.ls.dx[x].0[v] as usize != dw[v] } else { w.ls.dx[x].0[v] as usize > dw[v] }) { fail("star waste", &mut bad); } w.ls.dx[x] = Y0; w.ds = Y0;
            } }
        // symmetries
        if let Some(x) = Bits(touched).nth(0) { let mut cl = [0u64; N]; for v in 0..n { cl[v] = 1 + s.deg[v] as u64; } cl[x] = 99; refine(n, &gr, &mut cl); let au = autos(n, &gr, &cl, x); cnt[6] += 1; cnt[7] += au.len() as u64;
            for m in &au { let mut seen = 0u64; for v in 0..n { seen |= bit(m[v] as usize); } if seen != c.all || m[x] as usize != x || (0..n).any(|v| gr[v] == 0 && m[v] as usize != v) || (0..n).any(|v| { let mut z = 0; for y in Bits(gr[v]) { z |= bit(m[y] as usize); } z != gr[m[v] as usize] }) { fail("not a symmetry", &mut bad); } } }
    }
    let nb: u64 = bad.values().sum();
    println!("FORM5 seed={} fault={}: graphs {}, single edges {} (allowed {}), stars {} (allowed {}, with an end reached three times {}; waste exact {}), pairs of members {} (refused {}), vertices for symmetries {} ({} found), FAILURES {} {:?} time={:.0}s", seed, fault, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], cnt[5], cnt[10], cnt[8], cnt[9], cnt[6], cnt[7], nb, bad, t0.elapsed().as_secs_f64());
}
// the formulas for one, two and three new edges at a vertex against adding the edges and counting from scratch, with random limits so that both answers occur
fn formula_test(c0: &Cfg, e: &[u64], w: &mut Work, r: &mut Rng, tot: &[AtomicU64; 8], fails: &Mutex<BTreeMap<String, u64>>) {
    let mut c = c0.clone(); c.slow = false; c.f = 60;
    let s = St::from_adj(&c, e); w.load(&c, &s); let mut t3 = [0u64; N]; w.eval(&c, &mut t3); w.b2 = w.t2; w.b3 = t3; w.r = w.tr;
    let bad = |what: &str| { *fails.lock().unwrap().entry(format!("TESTFAIL formula: {}", what)).or_insert(0) += 1; };
    let (r0, p0) = plain(c.n, e); if (0..c.n).any(|v| r0[v] != w.r[v] as usize || (c.girth >= 5 && p0[v] != w.pent(v) as usize)) { bad("evaluation of a graph"); }
    let mx = *w.r[..c.n].iter().max().unwrap(); c.f = mx + r.below(7) as u8;
    if c.girth == 5 { let mp = *p0.iter().max().unwrap(); c.kmax = if r.below(3) == 0 { 255 } else { (mp + r.below(3)) as u8 }; }
    let pb = c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32; w.base(&c); w.bv = w.r; for v in w.dx.iter_mut().chain(w.dr.iter_mut()) { *v = [0; N]; } // no wastes in here
    let free: Vec<usize> = (0..c.n).filter(|&v| (s.deg[v] as usize) < c.d).collect(); if free.len() < 2 { return; }
    for _ in 0..30 {
        let x = free[r.below(free.len())]; let m = c.d - s.deg[x] as usize; let want = 1 + r.below(m.min(3)); let mut ys: Vec<u8> = vec![];
        for _ in 0..40 { if ys.len() == want { break; } let y = free[r.below(free.len())];
            let clash = match c.girth { 3 => w.b1[x] >> y & 1 == 1, 4 => w.b2[x] >> y & 1 == 1, 5 => w.b3[x] >> y & 1 == 1, _ => w.b3[x] >> y & 1 == 1 || w.b2[x] & w.b2[y] != 0 };
            if clash || ys.iter().any(|&z| z as usize == y || cyc(&c, &s, w, z as usize, y)) { continue; } ys.push(y as u8); }
        if ys.is_empty() { continue; }
        // plain count of the enlarged graph
        let (n, f, km) = (c.n, c.f as usize, c.kmax as usize);
        let count = |q: &[u8]| -> (Vec<usize>, Vec<usize>, bool) { let mut e2 = e.to_vec(); for &y in q { edge(&mut e2, x, y as usize); } let (rs, ps) = plain(n, &e2); let ok = rs.iter().all(|&q| q <= f) && (!pb || ps.iter().all(|&q| q <= km)); (rs, ps, ok) };
        w.inc.clear(); w.pin.clear(); let mut usable = true;
        for (i, &y) in ys.iter().enumerate() { let y = y as usize;
            tot[3].fetch_add(1, Ordering::Relaxed); let (rs, ps, _) = count(&[y as u8]); let ok = rs.iter().all(|&q| q <= f);
            let v = if c.girth >= 5 { w.one5(&c, x, y) } else { let o = w.star_any(x, &[y as u8]); if (0..n).any(|v| o[v] as usize != rs[v]) { bad("general formula, one edge"); } if V2::ld(&o).over(c.f) != 0 { None } else { let mut z = [0; N]; V2::ld(&o).sub(V2::ld(&w.r)).st(&mut z); Some(z) } };
            match v { Some(v) => { if !ok { bad("edge accepted wrongly"); } if (0..n).any(|i| w.r[i] as usize + v[i] as usize != rs[i]) { bad("edge increments"); } w.inc.push(v); } None => { if ok { bad("edge refused wrongly"); } usable = false; break; } }
            if pb { let q = w.pent_one(x, y); if (0..n).any(|v| (w.p[v] + q[v]) as usize != ps[v]) { bad("pentagons, one edge"); } w.pin.push(q); if ps.iter().any(|&q| q > km) { usable = false; break; } }
            w.idx[x][y] = i as u16;
        }
        if !usable { continue; }
        if c.girth < 5 { let (rs, _, _) = count(&ys); let o = w.star_any(x, &ys); if (0..n).any(|v| o[v] as usize != rs[v]) { bad("general formula, star"); } }
        let mut all = true;
        for (k, &(i, j)) in [(0, 1), (0, 2), (1, 2)].iter().enumerate() { if j >= ys.len() { continue; }
            let q = [ys[i], ys[j]]; let (rs, ps, ok) = count(&q); let y = w.pair(&c, x, q[0] as usize, q[1] as usize, k, pb); let y = y && !(c.fault == 5 && w.r[x] as u32 + 2 > c.f as u32);
            tot[4].fetch_add(1, Ordering::Relaxed); if ok { tot[5].fetch_add(1, Ordering::Relaxed); }
            if y != ok { bad(if ok { "pair refused wrongly" } else { "pair accepted wrongly" }); }
            if y && ((0..n).any(|v| w.wv[k][v] as usize != rs[v]) || (pb && (0..n).any(|v| w.qv[k][v] as usize != ps[v]))) { bad("values of a pair"); }
            if w.slow_star(&c, x, &q, pb) != ok { bad("general evaluator"); }
            all &= y;
        }
        if ys.len() == 3 { let (_, _, ok) = count(&ys);
            tot[4].fetch_add(1, Ordering::Relaxed); if ok { tot[5].fetch_add(1, Ordering::Relaxed); }
            if ok && !all { bad("star refused because of a pair"); }
            if all { let y = w.triple(&c, x, ys[0] as usize, ys[1] as usize, ys[2] as usize, 0, 1, 2, pb); if ok && !y { bad("star refused wrongly"); }
                if y && !ok { if c.girth >= 5 { bad("star accepted wrongly"); } else { tot[6].fetch_add(1, Ordering::Relaxed); } } } // girth 3, 4: the test may be too kind, never too strict
            if w.slow_star(&c, x, &ys, pb) != ok { bad("general evaluator"); }
        }
    }
}
// r(v) by listing walks one by one, and pentagons through v by listing closed walks: shares nothing with eval
fn plain(n: usize, a: &[u64]) -> (Vec<usize>, Vec<usize>) {
    let mut r = vec![0; n]; let mut p = vec![0; n];
    for v in 0..n { let mut seen = vec![false; n]; seen[v] = true; let mut cnt = 1; let mut pp = 0;
        for x in 0..n { if a[v] >> x & 1 == 0 { continue; } cnt += 1; seen[x] = true;
            for y in 0..n { if a[x] >> y & 1 == 0 || y == v { continue; } cnt += 1; seen[y] = true;
                for z in 0..n { if a[y] >> z & 1 == 0 || z == x { continue; } cnt += 1; seen[z] = true;
                    if z != v { for t in 0..n { if a[z] >> t & 1 == 1 && a[t] >> v & 1 == 1 && t != y && t != x && t != v { pp += 1; } } } } } }
        r[v] = cnt - seen.iter().filter(|&&q| q).count(); p[v] = pp / 2; }
    (r, p)
}
// plant files secs seed [show=permille] : full searches from a shown part of a known graph; the graph must be among the results
fn cmd_plant(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let fault: u32 = arg(a, "fault", 0); let show: usize = arg(a, "show", 500); let nmin: usize = arg(a, "nmin", 0); let nmax: usize = arg(a, "nmax", 99); let mx: u64 = arg(a, "max", 3000); let th: usize = arg(a, "threads", 1); let mix = arg(a, "mix", 0u32) == 1; let only: String = arg(a, "case", String::new());
    let mut r = Rng(seed); let t0 = Instant::now(); let ids: Vec<usize> = (0..known.len()).filter(|&i| known[i].n >= nmin && known[i].n <= nmax).collect(); let info: Vec<(u8, usize, Vec<usize>)> = known.iter().map(|k| facts(k.n, &k.a)).collect();
    let (mut runs, mut found, mut lost, mut cut, mut cls, mut sols, mut big) = (0, 0, 0, 0, 0u64, 0, 0u64); let mut per: BTreeMap<(usize, usize), (u64, u64, u64)> = BTreeMap::new();
    while t0.elapsed().as_secs_f64() < secs {
        let i = ids[r.below(ids.len())]; let k = &known[i]; let (g, m, p) = &info[i];
        // start as the real search does: a root with the most pentagons (or on a short cycle) with its 2-ball, then random edges on top
        let root = (0..k.n).filter(|&v| *g != 5 || p[v] == *m).nth(0).unwrap(); let mut e = vec![0u64; k.n]; for x in Bits(k.a[root] | bit(root)) { for y in Bits(k.a[x]) { edge(&mut e, x, y); } }
        for x in 0..k.n { for y in Bits(k.a[x]) { if y < x && r.below(1000) < show { edge(&mut e, x, y); } } }
        let q = shuffled(k.n, &mut r); let (b, mut e) = (relabel(k.n, &k.a, &q), relabel(k.n, &e, &q));
        let mut c = cfg_of(k, *g, *m); if !only.is_empty() { let nm = if c.quad != 0 { "q1" } else if *g >= 5 { "p" } else { quad_case(k.n, &k.a).0 }; if nm != only { continue; } }
        if c.quad != 0 { c.quad = quads(&b); for v in Bits(c.quad) { for y in Bits(b[v]) { edge(&mut e, v, y); } } }
        c.dd = true; if mix { random_options(&mut c, &mut r); } c.fault = fault; if fault == 1 { c.f -= 1; } if fault == 19 && c.qm > 0 { c.qm += 1; }
        let cs = Case { name: "plant".into(), cfg: c, start: vec![e] };
        let o = match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| search(&cs, &Run { threads: th, verbose: false, maxcls: mx, ck: "", every: 1e9, chunk: 20000, stop_after: 0 }))) { Ok(o) => o, Err(x) => { println!("  panic {}", why(x)); lost += 1; continue; } };
        let mut pool = Pool::default(); for x in &o.sols { pool.insert(k.n, x, i64::MAX); }
        let hit = !pool.insert(k.n, &b, i64::MAX); runs += 1; cls += o.classes; big = big.max(o.classes); sols += o.sols.len();
        let z = per.entry((k.d, k.n)).or_default(); z.0 += 1; z.2 = z.2.max(o.classes);
        if hit { found += 1; z.1 += 1; } else if !o.complete { cut += 1; } else { lost += 1; }
    }
    println!("PLANT seed={} fault={} show={}/1000: searches {}, hidden graph found {}, LOST {}, cut by the class limit {}, classes {} (largest search {}), graphs found in all {} time={:.0}s", seed, fault, show, runs, found, lost, cut, cls, big, sols, t0.elapsed().as_secs_f64());
    println!("  per (degree, order): (searches, found, largest search in classes) {:?}", per);
}

// cmp files secs seed [show=] : the fast closure against the old one on random parts of known graphs (girth >=5), without hints
fn cmd_cmp(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let dd: u32 = arg(a, "dd", 0); let nmin: usize = arg(a, "nmin", 0);
    let info: Vec<(u8, usize, Vec<usize>)> = known.iter().map(|k| facts(k.n, &k.a)).collect(); let gmin: u8 = arg(a, "gmin", 3); let gmax: u8 = arg(a, "gmax", 9); let ids: Vec<usize> = (0..known.len()).filter(|&i| info[i].0 >= gmin && info[i].0 <= gmax && known[i].n >= nmin).collect();
    let t0 = Instant::now(); let mut r = Rng(seed); let mut w = Work::new(); let mut k5 = K5::new(); let mut cnt = [0u64; 12]; let mut tm = [0f64; 2];
    while t0.elapsed().as_secs_f64() < secs {
        let i = ids[r.below(ids.len())]; let k = &known[i]; let (g, m, _) = &info[i]; let b = relabel(k.n, &k.a, &shuffled(k.n, &mut r)); let mut e = part(k.n, &b, &mut r);
        let mut c = cfg_for(k, *g, *m); c.dd = dd >= 1; c.nodd = dd == 0; c.strict = true; if r.below(4) == 0 { c.kmax = 255; if *g == 6 { c.girth = 5; } if r.below(2) == 0 { c.girth = 3; } } c.slow = c.girth < 5; if r.below(3) == 0 && c.f > 0 { c.f -= 1; }
        if r.below(3) == 0 { // a wrong edge somewhere
            let q: Vec<usize> = (0..k.n).filter(|&v| (pc(e[v]) as usize) < k.d).collect(); if q.len() > 1 { let (x, y) = (q[r.below(q.len())], q[r.below(q.len())]); if x != y && e[x] >> y & 1 == 0 { edge(&mut e, x, y); } } }
        let s0 = arrange(&c, &St::from_adj(&c, &e)); let u = s0.untouched(&c); k5.quad = 0; let (mut s1, mut s2) = (s0.clone(), s0.clone());
        w.ls.reset(&s1, u); let t = Instant::now(); let v1 = close(&c, &mut s1, &mut w, None); tm[0] += t.elapsed().as_secs_f64();
        k5.ls.reset(&s2, u); let t = Instant::now(); let v2 = close5(&c, &mut s2, &mut k5, None, &|_| false); tm[1] += t.elapsed().as_secs_f64();
        cnt[0] += 1; cnt[1 + v1 as usize] += 1;
        // with untouched vertices the choices made without loss of generality may differ, so only states without them must agree exactly
        let msg = if u != 0 && (v1 != v2 || (v1 == V::Open && s1.adj != s2.adj)) { cnt[4] += 1; "" } else if v1 != v2 { if dd >= 1 && v2 == V::Dead { cnt[8] += 1; "" } else { "verdict" } } else if v1 != V::Open { "" } else if s1.adj != s2.adj { if colour0(k.n, &s1.adj).1 == colour0(k.n, &s2.adj).1 { cnt[5] += 1; "" } else if dd >= 1 { cnt[9] += 1; "" } else { "graph" } }
            else { let unt = s1.untouched(&c); let mut m = ""; cnt[6] += 1; if unt == 0 { cnt[7] += 1; } for x in 0..k.n { if s1.cand[x] != s2.cand[x] { if s2.cand[x] & !s1.cand[x] == 0 && dd >= 1 { cnt[10] += 1; } else { m = "candidates"; } } if s1.deg[x] > 0 && (s1.deg[x] as usize) + 1 < k.d { let mut a = w.ls.tab[x].list(); let mut b = k5.ls.tab[x].list(); a.sort(); b.sort(); if a != b { if dd >= 1 && b.iter().all(|z| a.contains(z)) { cnt[11] += 1; } else { m = "stars"; println!("x={} missing {} old {} new {}; only old {:?} only new {:?} untouched {:?}", x, k.d - s1.deg[x] as usize, a.len(), b.len(), a.iter().filter(|z| !b.contains(z)).take(5).map(|z| Bits(*z).collect::<Vec<_>>()).collect::<Vec<_>>(), b.iter().filter(|z| !a.contains(z)).take(5).map(|z| Bits(*z).collect::<Vec<_>>()).collect::<Vec<_>>(), Bits(unt).collect::<Vec<_>>()); } } } } m };
        if !msg.is_empty() { println!("DIFFERENT {}: n={} d={} girth={} kmax={} f={} old {:?} edges {} new {:?} edges {} start {:?}", msg, k.n, k.d, c.girth, c.kmax, c.f, v1, edges(&s1.adj[..k.n]), v2, edges(&s2.adj[..k.n]), e); if arg(a, "go", 0) == 0 { return; } }
    }
    println!("CMP dd={} compared {}: dead {} solved {} open {} (different choices of untouched vertices {}, same up to names {}, identical graphs {}, of these without untouched vertices {}); with wastes: new one dead earlier {} other graph {} fewer candidates at {} fewer stars at {}; time old {:.2}s new {:.2}s", dd, cnt[0], cnt[1], cnt[2], cnt[3], cnt[4], cnt[5], cnt[6], cnt[7], cnt[8], cnt[9], cnt[10], cnt[11], tm[0], tm[1]);
}
// cmp2 files secs seed: a child closed with the tables of its parent against the same child closed from nothing (new closure only)
fn cmd_cmp2(a: &[String]) {
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let dd: u32 = arg(a, "dd", 0); let nmin: usize = arg(a, "nmin", 0);
    let info: Vec<(u8, usize, Vec<usize>)> = known.iter().map(|k| facts(k.n, &k.a)).collect(); let gmin: u8 = arg(a, "gmin", 3); let gmax: u8 = arg(a, "gmax", 9); let ids: Vec<usize> = (0..known.len()).filter(|&i| info[i].0 >= gmin && info[i].0 <= gmax && known[i].n >= nmin).collect();
    let t0 = Instant::now(); let mut r = Rng(seed); let mut k5 = K5::new(); let mut l1 = L5::new(); let mut cnt = [0u64; 12]; let mut tm = [0f64; 2];
    while t0.elapsed().as_secs_f64() < secs {
        let i = ids[r.below(ids.len())]; let k = &known[i]; let (g, m, _) = &info[i]; let b = relabel(k.n, &k.a, &shuffled(k.n, &mut r)); let e = part(k.n, &b, &mut r);
        let mut c = cfg_for(k, *g, *m); c.dd = dd >= 1; c.nodd = dd == 0; c.strict = true; if r.below(4) == 0 { c.kmax = 255; if *g == 6 { c.girth = 5; } if r.below(2) == 0 { c.girth = 3; } }
        let mut p = arrange(&c, &St::from_adj(&c, &e)); k5.quad = 0; k5.ls.reset(&p, p.untouched(&c)); if close5(&c, &mut p, &mut k5, None, &|_| false) != V::Open { continue; }
        std::mem::swap(&mut k5.ls, &mut l1); let unt = p.untouched(&c);
        for _ in 0..4 {
            let xs: Vec<usize> = (0..k.n).filter(|&x| p.deg[x] > 0 && (p.deg[x] as usize) < k.d).collect(); if xs.is_empty() { break; } let x = xs[r.below(xs.len())];
            let l: Vec<u64> = if k.d - p.deg[x] as usize == 1 { Bits(singles(&p, x, unt)).map(bit).collect() } else { l1.tab[x].list() }; if l.is_empty() { println!("EMPTY table of an open state"); return; }
            let k0 = add_star(&c, &p, x, l[r.below(l.len())]); let (mut s1, mut s2) = (k0.clone(), k0.clone());
            k5.ls.reset(&k0, k0.untouched(&c)); let t = Instant::now(); let v1 = close5(&c, &mut s1, &mut k5, None, &|_| false); tm[0] += t.elapsed().as_secs_f64(); let tab1: Vec<Vec<u64>> = (0..k.n).map(|v| if v1 == V::Open && k5.ls.known >> v & 1 == 1 { k5.ls.tab[v].list() } else { vec![] }).collect();
            k5.ls.reset(&k0, k0.untouched(&c)); let t = Instant::now(); let v2 = close5(&c, &mut s2, &mut k5, Some(&l1), &|_| false); tm[1] += t.elapsed().as_secs_f64();
            cnt[0] += 1; cnt[1 + v1 as usize] += 1;
            let mut msg = String::new();
            if v1 != v2 { if v2 == V::Dead || unt != 0 { cnt[5] += 1; } else { msg = format!("verdict {:?} {:?}", v1, v2); } } else if v1 == V::Open { if s1.adj != s2.adj { cnt[6] += 1; } else { cnt[7] += 1; for v in 0..k.n { if s1.cand[v] != s2.cand[v] { if s2.cand[v] & !s1.cand[v] == 0 { cnt[8] += 1; } else { msg = format!("candidates of {} {:?} {:?}", v, Bits(s1.cand[v]).collect::<Vec<_>>(), Bits(s2.cand[v]).collect::<Vec<_>>()); } }
                if k5.ls.known >> v & 1 == 1 { let t2 = k5.ls.tab[v].list(); if t2 != tab1[v] { let more: Vec<Vec<usize>> = t2.iter().filter(|q| !tab1[v].contains(q)).map(|&q| Bits(q).collect()).collect(); if more.is_empty() { cnt[9] += 1; } else { msg = format!("stars of {}: {} more {:?}, was untouched {:?}, now {:?}", v, more.len(), &more[..more.len().min(6)], Bits(unt).collect::<Vec<_>>(), Bits(s2.untouched(&c)).collect::<Vec<_>>()); } } } } } }
            if !msg.is_empty() { println!("DIFFERENT n={} d={} girth={} kmax={} f={} x={}: {}", k.n, k.d, c.girth, c.kmax, c.f, x, msg); if arg(a, "go", 0) == 0 { return; } }
        }
    }
    println!("CMP2 dd={} children {}: dead {} solved {} open {}; with the parent's tables: dead earlier {}, other graph {}, same graph {}, there fewer candidates at {}, fewer stars at {}; time from nothing {:.2}s inherited {:.2}s", dd, cnt[0], cnt[1], cnt[2], cnt[3], cnt[5], cnt[6], cnt[7], cnt[8], cnt[9], tm[0], tm[1]);
}
// cmp3 n case secs seed: random descents in a real case; at every state the old closure from nothing, the new one from nothing and the new one with the parent's tables
fn cmd_cmp3(a: &[String]) {
    let n: usize = a[0].parse().unwrap(); let secs: f64 = a[2].parse().unwrap(); let seed: u64 = a[3].parse().unwrap(); let dd: u32 = arg(a, "dd", 0); let go: u32 = arg(a, "go", 0);
    let cs = cases(n, 4); let cs = cs.iter().find(|q| q.name == a[1]).expect("case"); let mut c = cs.cfg.clone(); c.dd = dd >= 1; c.nodd = dd == 0; c.strict = true; c.qm = 0; c.slow = c.girth < 5;
    let t0 = Instant::now(); let mut r = Rng(seed); let mut w = Work::new(); let mut k5 = K5::new(); let mut l1 = L5::new(); let mut cnt = [0u64; 16]; let mut tm = [0f64; 3];
    'dive: while t0.elapsed().as_secs_f64() < secs {
        let mut p = St::from_adj(&c, &cs.start[r.below(cs.start.len())]); let mut have = false;
        loop {
            let mut k0 = arrange(&c, &p);
            if have { let xs: Vec<usize> = (0..n).filter(|&x| p.deg[x] > 0 && (p.deg[x] as usize) < 4).collect(); let x = xs[r.below(xs.len())]; let unt = p.untouched(&c);
                let l: Vec<u64> = if p.deg[x] == 3 { Bits(singles(&p, x, unt)).map(bit).collect() } else { l1.tab[x].list() }; k0 = add_star(&c, &p, x, l[r.below(l.len())]); }
            let q = if c.quad != 0 { quads(&k0.adj[..n]) } else { 0 }; let mut co = c.clone(); co.quad = q; k5.quad = q; let u = k0.untouched(&c);
            let (mut s1, mut s2, mut s3) = (k0.clone(), k0.clone(), k0.clone());
            w.ls.reset(&s1, u); let t = Instant::now(); let v1 = close(&co, &mut s1, &mut w, None); tm[0] += t.elapsed().as_secs_f64();
            k5.ls.reset(&s2, u); let t = Instant::now(); let v2 = close5(&c, &mut s2, &mut k5, None, &|_| false); tm[1] += t.elapsed().as_secs_f64();
            let count = |x: usize, l: Option<&L5>, o: &Work| -> usize { match l { Some(l) => if l.known >> x & 1 == 1 { l.tab[x].count(S) } else { 0 }, None => if o.ls.known >> x & 1 == 1 { o.ls.tab[x].list().len() } else { 0 } } };
            let two: Vec<usize> = (0..n).map(|x| count(x, Some(&k5.ls), &w)).collect(); let one: Vec<usize> = (0..n).map(|x| if v1 == V::Open { count(x, None, &w) } else { 0 }).collect();
            cnt[0] += 1; cnt[1 + v1 as usize] += 1; let mut msg = String::new();
            if v1 != v2 { if u == 0 { msg = format!("old {:?} new {:?}", v1, v2); } else { cnt[5] += 1; } } else if v1 == V::Open { if s1.adj != s2.adj { if s1.untouched(&c) == s2.untouched(&c) && u == s1.untouched(&c) { msg = "other edges, untouched vertices the same".into(); } cnt[6] += 1; } else { cnt[7] += 1; for v in 0..n { if s1.cand[v] != s2.cand[v] || one[v] != two[v] { msg = format!("at {}: candidates {} {} stars {} {}", v, pc(s1.cand[v]), pc(s2.cand[v]), one[v], two[v]); } } } }
            if have { k5.ls.reset(&s3, u); let t = Instant::now(); let v3 = close5(&c, &mut s3, &mut k5, Some(&l1), &|_| false); tm[2] += t.elapsed().as_secs_f64();
                if v3 != v2 { if v3 == V::Dead { cnt[8] += 1; } else if u == 0 { msg += &format!(" from nothing {:?} inherited {:?}", v2, v3); } else { cnt[9] += 1; } } else if v3 == V::Open { if s3.adj != s2.adj { cnt[10] += 1; } else { cnt[11] += 1; for v in 0..n { let k = count(v, Some(&k5.ls), &w); if s3.cand[v] & !s2.cand[v] != 0 || k > two[v] { msg += &format!(" inherited more at {}: candidates {} {} stars {} {}", v, pc(s2.cand[v]), pc(s3.cand[v]), two[v], k); } else if k < two[v] { cnt[12] += 1; } } } }
                if v3 != V::Open { continue 'dive; } } else if v2 != V::Open { break; }
            if !msg.is_empty() { println!("DIFFERENT edges {} -> {} {} untouched {} -> {} {}: {}", edges(&k0.adj[..n]), edges(&s1.adj[..n]), edges(&s2.adj[..n]), pc(u), pc(s1.untouched(&c)), pc(s2.untouched(&c)), msg); if go == 0 { return; } }
            p = if have { s3 } else { s2 }; std::mem::swap(&mut k5.ls, &mut l1); have = true;
        }
    }
    println!("CMP3 n={} {} dd={}: states {}: dead {} solved {} open {}; old/new: other verdict (with untouched) {}, other graph {}, same graph {}; inherited: dead earlier {}, other verdict (with untouched) {}, other graph {}, same graph {}, fewer stars at {}; us per closure old {:.0} new {:.0} inherited {:.0}", n, a[1], dd, cnt[0], cnt[1], cnt[2], cnt[3], cnt[5], cnt[6], cnt[7], cnt[8], cnt[9], cnt[10], cnt[11], cnt[12], tm[0] * 1e6 / cnt[0] as f64, tm[1] * 1e6 / cnt[0] as f64, tm[2] * 1e6 / cnt[0] as f64);
}
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.get(0).map(|s| s.as_str()) {
        Some("run") => cmd_run(&a[1..]),
        Some("test") => cmd_test(&a[1..]),
        Some("plant") => cmd_plant(&a[1..]),
        Some("test5") => cmd_test5(&a[1..]),
        Some("form5") => cmd_form5(&a[1..]),
        Some("cmp") => cmd_cmp(&a[1..]),
        Some("cmp2") => cmd_cmp2(&a[1..]),
        Some("cmp3") => cmd_cmp3(&a[1..]),
        _ => println!("usage: star run n d [case=] [threads=] [look=]"),
    }
}
