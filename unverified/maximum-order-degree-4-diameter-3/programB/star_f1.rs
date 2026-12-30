// star.rs - second independent engine: d-regular graphs (d=3,4) of diameter <=3 on n<=60 vertices.
//
// A state is a partial graph (edges certainly present) plus, for every unsaturated vertex x, the
// explicit list of admissible stars: the sets S of remaining neighbours x may still receive.
// Search = breadth first by number of edges, isomorph rejection, branching on a whole star
// (every completion of a state contains exactly one star at x, so no "edge excluded" memory is needed
// and merging isomorphic states loses nothing).
//
// Facts used (n > order reachable from a smaller degree, so every solution is d-regular):
//  W(v) = number of non-backtracking walks of length 0..3 from v, r(v) = W(v) - |B3(v)|, f = Moore - n.
//  Adding edges never lowers r; a d-regular graph has diameter <=3 iff r(v) <= f for all v.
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
    rule: u32,    // branching rule: 0 fewest children, 1 slowest growth per edge gained; +2: shortlist by growth per missing edge
    stop: usize,  // no further look-ahead once a vertex has at most this many surviving children
    exact: usize, // star lists longer than this are not tested exactly
    wide: usize,  // longer star lists are not written down at all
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
enum V { Dead, Solved, Open }

struct Work {
    nb: [[u8; 4]; N], deg: [u8; N], b1: [u64; N],
    b2: [u64; N], b3: [u64; N], r: [u8; N], s2: [u64; N], sl: [u64; 8], p: [u8; N], // sl[k] = vertices with f-r = k
    t2: [u64; N], ts: [i32; N], tr: [u8; N],
    inc: Vec<[u8; N]>, idx: Vec<[u16; N]>,
    ls: Lists, dem: Vec<Vec<u64>>, rs: Vec<[u64; N]>, far: [u64; N], acc: [u64; N], oneed: [u64; N], ocx: [u64; N], orow: Vec<[u64; N]>, hot: usize, good: Vec<bool>,
    closures: u64, probes: u64, passes: u64, inner: u64, why: [u64; 8],
}

impl Work {
    fn new() -> Work {
        Work { nb: [[Z as u8; 4]; N], deg: [0; N], b1: [0; N], b2: [0; N], b3: [0; N], r: [0; N], s2: [0; N], sl: [0; 8], p: [0; N], t2: [0; N], ts: [0; N], tr: [0; N],
            inc: Vec::with_capacity(1024), idx: vec![[0; N]; N], ls: Lists::new(), dem: vec![vec![]; N], rs: vec![[0; N]; N], far: [0; N], acc: [0; N], oneed: [0; N], ocx: [0; N], orow: vec![[0; N]; N], hot: N, good: vec![], closures: 0, probes: 0, passes: 0, inner: 0, why: [0; 8] }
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
    // exact r of the graph currently loaded; fills t2 (2-balls), optionally tr; false if some r exceeds f
    #[inline(always)]
    fn eval(&mut self, c: &Cfg, keep: bool) -> bool {
        self.probes += 1;
        let n = c.n; let lim = c.f as i32;
        for v in 0..n {
            let q = self.nb[v & 63];
            self.t2[v & 63] = self.b1[v & 63] | self.b1[q[0] as usize & 63] | self.b1[q[1] as usize & 63] | self.b1[q[2] as usize & 63] | self.b1[q[3] as usize & 63];
            self.ts[v & 63] = self.deg[q[0] as usize & 63] as i32 + self.deg[q[1] as usize & 63] as i32 + self.deg[q[2] as usize & 63] as i32 + self.deg[q[3] as usize & 63] as i32 - 4;
        }
        self.t2[Z] = 0; self.ts[Z] = 0;
        let mut ok = true;
        for v in 0..n {
            let q = self.nb[v & 63];
            let b3 = self.b1[v & 63] | self.t2[q[0] as usize & 63] | self.t2[q[1] as usize & 63] | self.t2[q[2] as usize & 63] | self.t2[q[3] as usize & 63];
            let dg = self.deg[v & 63] as i32;
            let w = 1 + dg + self.ts[v & 63] + self.ts[q[0] as usize & 63] + self.ts[q[1] as usize & 63] + self.ts[q[2] as usize & 63] + self.ts[q[3] as usize & 63] - dg * (dg - 1);
            let r = w - pc(b3) as i32;
            if keep { self.tr[v & 63] = r as u8; self.b3[v & 63] = b3; if r > lim { ok = false; } }
            else if r > lim { return false; }
        }
        ok
    }
    // pentagons through v in the loaded graph (girth >=5), using t2
    #[inline(always)]
    fn pent(&self, v: usize) -> u32 {
        let s2 = self.t2[v] & !self.b1[v]; let mut k = 0;
        for b in Bits(s2) { k += pc(self.b1[b] & s2) - 1; }
        k / 2
    }
    // is the loaded graph + star (x;ys) within all limits? (short cycles are tested by the caller)
    fn fits(&mut self, c: &Cfg, x: usize, ys: &[u8]) -> bool {
        if c.girth >= 5 && !c.slow { return self.star5(c, x, ys); }
        self.attach(x, ys);
        let mut ok = self.eval(c, false);
        if ok && c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32 {
            // every new pentagon passes through x, so only vertices within distance 2 of x can gain one
            for v in Bits(self.t2[x]) { if self.pent(v) > c.kmax as u32 { ok = false; break; } }
        }
        self.detach(x, ys);
        ok
    }
}

// ---------- exact tests by formula, valid when the state has girth >=5 ----------
// x gets new neighbours S = {y1..}, each at distance >=4 from x, pairwise at distance >=3. Walks are then determined
// by their ends, and the new walks of length <=3 from v end in: B2(yi) for v=x; B2(x) and B1(yj), j/=i, for v=yi;
// B1(yi) for v in N(x); B1(x) and S-yi for v in N(yi), plus x once more for each other yj at distance 2 from v;
// S for v at distance 2 from x; x for v at distance 2 from yi. r grows by the ends that were covered already
// or are reached twice.
impl Work {
    fn base5(&mut self, c: &Cfg) {
        self.sl = [0; 8];
        for v in 0..c.n { self.s2[v] = self.b2[v] & !self.b1[v]; let k = (c.f - self.r[v]) as usize; if k < 8 { self.sl[k] |= bit(v); } }
        if c.kmax < 255 { for v in 0..c.n { self.p[v] = self.pent(v) as u8; } }
    }
    fn single5(&mut self, c: &Cfg, x: usize, y: usize) -> Option<[u8; N]> {
        let (b3x, b3y) = (self.b3[x], self.b3[y]);
        let e = self.s2[x] & b3y; let g = self.s2[y] & b3x;
        if (e | g) & self.sl[0] != 0 || e & g & self.sl[1] != 0 { return None; }
        let mut v = [0u8; N]; let f = c.f;
        v[x] = pc(self.b2[y] & b3x) as u8; if self.r[x] + v[x] > f { return None; }
        v[y] = pc(self.b2[x] & b3y) as u8; if self.r[y] + v[y] > f { return None; }
        let (b1x, b1y) = (self.b1[x], self.b1[y]);
        for a in Bits(b1x & !bit(x)) { v[a] = pc(b1y & self.b3[a]) as u8; if self.r[a] + v[a] > f { return None; } }
        for a in Bits(b1y & !bit(y)) { v[a] = pc(b1x & self.b3[a]) as u8; if self.r[a] + v[a] > f { return None; } }
        for a in Bits(e) { v[a] += 1; } for a in Bits(g) { v[a] += 1; }
        if c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32 && !self.pent5(c, x, &[y as u8]) { return None; }
        Some(v)
    }
    fn star5(&mut self, c: &Cfg, x: usize, ys: &[u8]) -> bool {
        self.probes += 1;
        if c.fault == 5 && ys.len() > 1 && self.r[x] as u32 + ys.len() as u32 > c.f as u32 { return false; } // deliberate fault: one unit too much per new edge
        let m = ys.len(); let f = c.f as u32; let b3x = self.b3[x]; let s2x = self.s2[x];
        let y = [ys[0] as usize & 63, if m > 1 { ys[1] as usize & 63 } else { Z }, if m > 2 { ys[2] as usize & 63 } else { Z }];
        let mut sm = 0u64; let mut ny = 0u64; for i in 0..m { sm |= bit(y[i]); ny |= self.b1[y[i]]; }
        // vertices at distance 2 from x or from some yi: a bit-sliced sum of six indicator sets
        let a = [s2x & self.b3[y[0]], if m > 1 { s2x & self.b3[y[1]] } else { 0 }, if m > 2 { s2x & self.b3[y[2]] } else { 0 }];
        let b = [self.s2[y[0]], if m > 1 { self.s2[y[1]] } else { 0 }, if m > 2 { self.s2[y[2]] } else { 0 }];
        let d = [b[0] & b[1], (b[0] | b[1]) & b[2], (b[0] | b[1] | b[2]) & b3x];
        let (s0, c0) = (a[0] ^ a[1] ^ a[2], (a[0] & a[1]) | (a[2] & (a[0] ^ a[1])));
        let (s1, c1) = (d[0] ^ d[1] ^ d[2], (d[0] & d[1]) | (d[2] & (d[0] ^ d[1])));
        let k0 = s0 ^ s1; let k = s0 & s1; let k1 = c0 ^ c1 ^ k; let k2 = (c0 & c1) | (k & (c0 ^ c1));
        let sl = &self.sl;
        let bad = ((k0 | k1 | k2) & sl[0]) | ((k1 | k2) & sl[1]) | ((k2 | (k1 & k0)) & sl[2]) | (k2 & sl[3]) | (k2 & (k0 | k1) & sl[4]) | (k2 & k1 & sl[5]);
        if bad & !ny != 0 { return false; }
        // x
        let (mut t, mut u) = (0, 0u64); for i in 0..m { t += pc(self.b2[y[i]]); u |= self.b2[y[i]]; }
        if self.r[x] as u32 + t - pc(u & !b3x) > f { return false; }
        // yi
        for i in 0..m { let bi = self.b3[y[i]]; if self.r[y[i]] as u32 + pc((self.b2[x] | (ny & !self.b1[y[i]])) & bi) > f { return false; } }
        // neighbours of x
        for a in Bits(self.b1[x] & !bit(x)) { if self.r[a] as u32 + pc(ny & self.b3[a]) > f { return false; } }
        // neighbours of yi
        for i in 0..m { let e = self.b1[x] | (sm & !bit(y[i])); for v in Bits(self.b1[y[i]] & !bit(y[i])) {
            let mut q = self.r[v] as u32 + pc(e & self.b3[v]); for j in 0..m { if j != i { q += (b[j] >> v & 1) as u32; } }
            if q > f { return false; }
        } }
        c.kmax == 255 || 2 * (c.kmax as u32 + 1) > f || self.pent5(c, x, ys)
    }
    // pentagon bound after adding the star: each new pentagon runs through x and one or two of the new edges
    fn pent5(&self, c: &Cfg, x: usize, ys: &[u8]) -> bool {
        let mut inc = [0u8; N]; let mut any = 0u64;
        for i in 0..ys.len() { let y = ys[i] as usize;
            for z in Bits(self.s2[x] & self.s2[y]) {
                let q = (self.b1[z] & (self.b1[x] | self.b1[y]) & !bit(z)) | bit(x) | bit(y) | bit(z); any |= q; for v in Bits(q) { inc[v] += 1; }
            }
            for j in 0..i { let y2 = ys[j] as usize;
                for b in Bits(self.b1[y2] & !bit(y2) & self.s2[y]) { let q = (self.b1[b] & self.b1[y] & !bit(b)) | bit(x) | bit(y) | bit(y2) | bit(b); any |= q; for v in Bits(q) { inc[v] += 1; } }
            }
        }
        for v in Bits(any) { if self.p[v] + inc[v] > c.kmax { return false; } }
        true
    }
}

#[inline(always)]
fn over2(r: &[u8; N], a: &[u8; N], b: &[u8; N], f: u8) -> bool { let mut m = 0u8; for i in 0..N { m |= (r[i].wrapping_add(a[i]).wrapping_add(b[i]) > f) as u8; } m != 0 }
#[inline(always)]
fn over3(r: &[u8; N], a: &[u8; N], b: &[u8; N], e: &[u8; N], f: u8) -> bool { let mut m = 0u8; for i in 0..N { m |= (r[i].wrapping_add(a[i]).wrapping_add(b[i]).wrapping_add(e[i]) > f) as u8; } m != 0 }

macro_rules! dead { ($s:expr, $w:expr, $k:expr, $why:expr) => {{ if $s.truth.is_some() { panic!("TESTFAIL completable state declared dead: {}", $why); } $w.why[$k] += 1; return V::Dead; }} }

// does star set s (canonical form) agree with the hidden truth at x?
fn matches_truth(s: &St, unt: u64, x: usize, st: u64) -> bool {
    let t = s.truth.as_ref().unwrap(); let want = t[x] & !s.adj[x];
    want & !unt == st & !unt && pc(want & unt) == pc(st & unt)
}
fn check_star_list(s: &St, unt: u64, x: usize, l: &[u64], what: &str) {
    if s.truth.is_some() && !l.iter().any(|&q| matches_truth(s, unt, x, q)) { panic!("TESTFAIL true star of {} missing after {}", x, what); }
}

// Star lists are kept between passes and handed from parent to child: adding edges never lowers r and
// candidate sets only shrink, so a star once inadmissible stays inadmissible. Lists are canonical in the
// untouched vertices of the reference state (`unt`); `refresh` rewrites them for a later state.
#[derive(Clone)]
struct Lists { known: u64, unt: u64, adj: [u64; N], l: Vec<Vec<u64>>, pt: Vec<[u64; N]>, stale: u64, lost: [u64; N] } // stale: pair table to be rebuilt
impl Lists {
    fn new() -> Lists { Lists { known: 0, unt: 0, adj: [0; N], l: vec![vec![]; N], pt: vec![[0; N]; N], stale: !0, lost: [0; N] } }
    fn copy_from(&mut self, o: &Lists) { self.known = o.known; self.unt = o.unt; self.adj = o.adj; self.stale = o.stale; for x in Bits(o.known) { self.l[x].clone_from(&o.l[x]); self.pt[x] = o.pt[x]; } }
    fn reset(&mut self, s: &St, unt: u64) { self.known = 0; self.stale = !0; self.unt = unt; self.adj = s.adj; }
    // rewrite the lists of an earlier state (own ones, or those of the parent) for the present one
    fn refresh(&mut self, src: Option<&Lists>, d: usize, s: &St, unt: u64, rp: u64) {
        if let Some(o) = src { self.known = o.known; self.unt = o.unt; self.adj = o.adj; self.stale = o.stale; }
        let k = self.unt & !unt; // touched since the lists were made
        if k != 0 { self.stale = !0; }
        let mut buf: Vec<u64> = vec![];
        for x in Bits(self.known) {
            if s.deg[x] as usize == d { self.known &= !bit(x); self.l[x].clear(); continue; }
            let ln = s.adj[x] & !self.adj[x]; let cx = s.cand[x];
            if k == 0 && ln == 0 {
                if let Some(o) = src { self.l[x].clone_from(&o.l[x]); if self.stale >> x & 1 == 0 { self.pt[x] = o.pt[x]; } }
                self.shrink(x, d - s.deg[x] as usize, cx, unt, rp, |q| q & !cx == 0);
                continue;
            }
            buf.clear();
            {
                let from: &[u64] = match src { Some(o) => &o.l[x], None => &self.l[x] };
                // many newly touched vertices: a list with "any untouched" members is cheaper to make again
                if pc(k) > 3 && from.iter().any(|&q| q & self.unt != 0) { self.known &= !bit(x); buf.clear(); }
                else {
                    self.stale |= bit(x);
                    for &q in from {
                        let p = q & !self.unt; let ju = pc(q & self.unt);
                        // j "any untouched" members: some of them may be the newly touched ones
                        let mut sub = 0u64;
                        loop {
                            let a = pc(sub);
                            if a <= ju && pc(unt) >= ju - a {
                                let z = p | sub | low_n(unt, (ju - a) as usize);
                                if z & ln == ln && z & !ln & !cx == 0 { buf.push(z & !ln); }
                            }
                            if ju == 0 { break; }
                            sub = sub.wrapping_sub(k) & k; if sub == 0 { break; }
                        }
                    }
                }
            }
            std::mem::swap(&mut self.l[x], &mut buf);
        }
        self.unt = unt; self.adj = s.adj;
    }
    // Keep the stars of x that satisfy `keep` and bring the pair table along: a pair goes when its last star goes.
    // Returns (something removed, pair table changed, union, intersection of the stars left).
    fn shrink<F: FnMut(u64) -> bool>(&mut self, x: usize, m: usize, cx: u64, unt: u64, rp: u64, mut keep: F) -> (bool, bool, u64, u64) {
        let mut l = std::mem::take(&mut self.l[x]);
        let (mut un, mut ic) = (0u64, !0u64); let mut a = 0u64; let mut nr = 0usize; let before = l.len();
        let lost = &mut self.lost; let track = m >= 2 && unt == 0 && self.stale >> x & 1 == 0;
        l.retain(|&q| {
            if keep(q) { un |= q; ic &= q; return true; }
            if track { nr += 1; let mut k = q; while k != 0 { let y = k.trailing_zeros() as usize & 63; if a >> y & 1 == 0 { a |= bit(y); lost[y] = 0; } lost[y] |= q; k &= k - 1; } }
            false
        });
        let gone = l.len() != before; let mut ch = false;
        self.l[x] = l;
        if gone && self.stale >> x & 1 == 0 && m >= 2 {
            if !track { ch = self.pairs(x, cx, unt, rp); }
            else if m >= 3 && nr * 6 > self.l[x].len() { ch = self.pairs(x, cx, unt, rp); }
            else {
                if m >= 3 { for &q in &self.l[x] { let h = q & a; if h & h.wrapping_sub(1) != 0 { let mut k = h; while k != 0 { self.lost[k.trailing_zeros() as usize & 63] &= !q; k &= k - 1; } } } }
                for y in Bits(a) { let z = self.lost[y] & !bit(y) & self.pt[x][y]; if z != 0 { ch = true; self.pt[x][y] &= !z; } }
            }
        }
        (gone, ch, un, ic)
    }
    // pairs that occur together in a star of x; true if the table changed
    fn pairs(&mut self, x: usize, cx: u64, unt: u64, rp: u64) -> bool {
        let mut np = [0u64; N];
        if unt == 0 { for &q in &self.l[x] { let mut k = q; while k != 0 { np[k.trailing_zeros() as usize & 63] |= q; k &= k - 1; } } }
        else { for &q in &self.l[x] {
            let qt = q & !unt; let k = pc(q & unt);
            for y in Bits(qt) { np[y] |= qt; if k > 0 { np[y] |= rp; } }
            if k > 0 { np[Z] |= qt; if k > 1 { np[Z] |= rp; } }
        } }
        let mut ch = false;
        for y in Bits(cx & !unt) { let z = np[y] & cx & !bit(y); ch |= self.pt[x][y] != z; self.pt[x][y] = z; }
        for t in Bits(cx & rp) { let z = np[Z] & cx & !bit(t); ch |= self.pt[x][t] != z; self.pt[x][t] = z; }
        ch
    }
}

fn low_n(mut u: u64, k: usize) -> u64 { let mut r = 0; for _ in 0..k { if u != 0 { r |= u & u.wrapping_neg(); u &= u - 1; } } r }

// compatible pairs at a touched vertex x: short-cycle and sum tests only
fn pair_table(c: &Cfg, s: &St, w: &mut Work, x: usize, unt: u64, rp: u64, touched: u64, t0: usize) {
    let cx = s.cand[x]; let l: Vec<usize> = Bits(cx & touched).collect(); let mut row = [0u64; N];
    for i in 0..l.len() { for j in 0..i { let (y, z) = (l[i], l[j]);
        if !cyc(c, s, w, y, z) && !over2(&w.r, &w.inc[w.idx[x][y] as usize], &w.inc[w.idx[x][z] as usize], c.f) { row[y] |= bit(z); row[z] |= bit(y); }
    } }
    if cx & unt != 0 {
        let mut tp = 0; for &y in &l { if !over2(&w.r, &w.inc[w.idx[x][y] as usize], &w.inc[w.idx[x][t0] as usize], c.f) { row[y] |= rp; tp |= bit(y); } }
        for t in Bits(rp) { w.ls.pt[x][t] = tp | (rp & !bit(t)); }
    }
    for &y in &l { w.ls.pt[x][y] = row[y]; }
}
// All stars at x inside the pair table that meet every demand and the sum test, or None if more than `limit`.
// Each set is met once: members are picked from the smallest unmet demand, earlier picks are then excluded.
struct Gen<'a> { c: &'a Cfg, w: &'a Work, x: usize, unt: u64, t0: usize, us: u64, limit: usize, out: Vec<u64>, steps: usize }
impl<'a> Gen<'a> {
    fn go(&mut self, set: u64, mut avail: u64, left: usize) -> bool {
        self.steps += 1; if self.steps > 4 * self.limit.min(1 << 40) { return false; }
        let mut d = avail; let mut open = false;
        for &h in &self.w.dem[self.x] { if h & set == 0 { let t = h & avail; if t == 0 { return true; } if !open || pc(t) < pc(d) { d = t; } open = true; } }
        if left == 1 {
            for &h in &self.w.dem[self.x] { if h & set == 0 { d &= h; } }
            for y in Bits(d) { let q = set | bit(y); let qu = q & self.unt; if qu != low_n(self.us, pc(qu) as usize) { continue; } if self.sum_ok(q) { self.out.push(q); if self.out.len() > self.limit { return false; } } }
            return true;
        }
        for y in Bits(d) { avail &= !bit(y); if !self.go(set | bit(y), avail & self.w.ls.pt[self.x][y], left - 1) { return false; } }
        true
    }
    fn sum_ok(&self, q: u64) -> bool {
        let w = self.w; if pc(q) < 3 { return true; }
        let mut v = [0usize; 3]; let mut k = 0; for y in Bits(q) { v[k] = w.idx[self.x][if self.unt >> y & 1 == 1 { self.t0 } else { y }] as usize; k += 1; }
        !over3(&w.r, &w.inc[v[0]], &w.inc[v[1]], &w.inc[v[2]], self.c.f) || pc(q & self.unt) >= 2
    }
}
fn gen_list(c: &Cfg, s: &St, w: &Work, x: usize, unt: u64, t0: usize, limit: usize) -> Option<Vec<u64>> {
    let m = c.d - s.deg[x] as usize; let us = low_n(s.cand[x] & unt, 3);
    let mut g = Gen { c, w, x, unt, t0, us, limit, out: vec![], steps: 0 };
    if g.go(0, (s.cand[x] & !unt) | us, m) { Some(g.out) } else { None }
}
// may the touched vertices y,z both become neighbours of x?
#[inline(always)]
fn pair_ok(c: &Cfg, s: &St, w: &mut Work, x: usize, y: usize, z: usize) -> bool {
    if cyc(c, s, w, y, z) { return false; }
    if s.deg[x] > 0 && over2(&w.r, &w.inc[w.idx[x][y] as usize], &w.inc[w.idx[x][z] as usize], c.f) { return false; }
    w.fits(c, x, &[y as u8, z as u8])
}
// would a common new neighbour of y and z close a cycle that is too short?
#[inline(always)]
fn cyc(c: &Cfg, s: &St, w: &Work, y: usize, z: usize) -> bool {
    match c.girth { 3 => false, 4 => s.adj[y] >> z & 1 == 1, 5 => w.b2[y] >> z & 1 == 1, _ => w.b3[y] >> z & 1 == 1 }
}
// is an inherited star still admissible for the present graph? (sum bound first, then the exact count)
fn star_ok(c: &Cfg, s: &St, w: &mut Work, x: usize, q: u64, unt: u64, t0: usize) -> bool {
    let mut ys = [0u8; 4]; let mut k = 0; for y in Bits(q) { ys[k] = y as u8; k += 1; }
    if k == 1 { return true; } // single edges were just tested
    for i in 0..k { for j in 0..i { if cyc(c, s, w, ys[i] as usize, ys[j] as usize) { return false; } } }
    let id = |w: &Work, y: u8| { let y = y as usize; w.idx[x][if unt >> y & 1 == 1 { t0 } else { y }] as usize };
    let bad = match k { 2 => over2(&w.r, &w.inc[id(w, ys[0])], &w.inc[id(w, ys[1])], c.f), _ => over3(&w.r, &w.inc[id(w, ys[0])], &w.inc[id(w, ys[1])], &w.inc[id(w, ys[2])], c.f) };
    if bad && q & unt == 0 { return false; }
    w.fits(c, x, &ys[..k])
}

fn close(c: &Cfg, s: &mut St, w: &mut Work, mut src: Option<&Lists>) -> V {
    w.closures += 1;
    let n = c.n; let d = c.d; let exact = if src.is_some() { c.exact.min(c.xkid) } else { c.exact };
    'edges: loop {
        w.load(c, s); w.passes += 1;
        if !w.eval(c, true) { dead!(s, w, 0, "r too large"); }
        w.b2 = w.t2; w.r = w.tr;
        for v in n..N { w.r[v] = 0; }
        if c.girth >= 5 { for v in 0..n { if pc(w.b2[v]) as i32 != 1 + s.deg[v] as i32 + w.ts[v] { dead!(s, w, 1, "short cycle"); } } }
        if c.girth == 4 { for v in 0..n { for a in Bits(s.adj[v]) { if s.adj[a] & s.adj[v] != 0 { dead!(s, w, 1, "triangle"); } } } }
        if c.girth >= 6 { for v in 0..n { if w.pent(v) > 0 { dead!(s, w, 1, "pentagon"); } } }
        if c.kmax < 255 { for v in 0..n { if w.pent(v) > c.kmax as u32 { dead!(s, w, 1, "too many pentagons"); } } }
        let mut unsat = 0u64; let mut unt = 0u64;
        for v in 0..n { if (s.deg[v] as usize) < d { unsat |= bit(v); } if s.deg[v] == 0 { unt |= bit(v); } }
        if unsat == 0 { return V::Solved; }
        let nunt = pc(unt); let t0 = if unt != 0 { low(unt) } else { Z };
        let touched = unsat & !unt;
        // Untouched vertices are interchangeable. Canonical stars use at most the three lowest, one more
        // stands for every other one, so the pair, support and star rules look at four of them only.
        let rp = low_n(unt, 4);
        let act = touched | rp;
        // ---- single edges: short cycles, then exact r and pentagon counts
        w.inc.clear();
        if c.girth >= 5 { w.base5(c); }
        let b3 = w.b3; // eval(keep) overwrites it
        for x in Bits(touched) {
            let mut list = s.cand[x] & touched & !(bit(x) | (bit(x) - 1));
            if s.cand[x] & unt != 0 { list |= bit(t0); }
            for y in Bits(list) {
                let mut ok = match c.girth { 3 => true, 4 => s.adj[x] & s.adj[y] == 0, 5 => b3[x] >> y & 1 == 0, _ => b3[x] >> y & 1 == 0 && w.b2[x] & w.b2[y] == 0 };
                if ok && c.girth >= 5 && !c.slow {
                    match w.single5(c, x, y) {
                        Some(v) => { let k = w.inc.len() as u16; w.inc.push(v); w.idx[x][y] = k; w.idx[y][x] = k; continue; }
                        None => ok = false,
                    }
                } else if ok {
                    w.attach(x, &[y as u8]);
                    ok = w.eval(c, true);
                    if ok && c.kmax < 255 && 2 * (c.kmax as u32 + 1) <= c.f as u32 { for v in Bits(w.t2[x]) { if w.pent(v) > c.kmax as u32 { ok = false; break; } } }
                    w.detach(x, &[y as u8]);
                }
                if ok {
                    let mut v = [0u8; N]; for i in 0..n { v[i] = w.tr[i] - w.r[i]; }
                    let k = w.inc.len() as u16; w.inc.push(v); w.idx[x][y] = k; w.idx[y][x] = k;
                } else if y == t0 { for t in Bits(unt) { s.drop_c(x, t); } }
                else { s.drop_c(x, y); }
            }
        }
        w.b3 = b3;
        // ---- degree rule
        let mut forced = false; let mut wl: Option<(usize, u64)> = None;
        for x in Bits(unsat) {
            let m = d as u32 - s.deg[x] as u32; if m == 0 { continue; }
            let k = pc(s.cand[x]); let kt = pc(s.cand[x] & !unt);
            if k < m { dead!(s, w, 2, "too few candidates"); }
            if k == m { for y in Bits(s.cand[x]) { if s.cand[x] >> y & 1 == 1 { s.link(d, x, y); } } if (s.deg[x] as usize) < d { dead!(s, w, 2, "forced edge impossible"); } forced = true; }
            else if kt < m && touched >> x & 1 == 1 { wl = Some((x, low_n(unt, (m - kt) as usize))); } // at least m-kt untouched neighbours
        }
        if forced { continue 'edges; }
        if let Some((x, q)) = wl { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
        // ---- star lists for this state
        w.ls.refresh(src.take(), d, s, unt, rp);
        let mut untested = touched; // vertices whose stars still need the exact test in this pass
        if s.truth.is_some() { for x in Bits(w.ls.known) { check_star_list(s, unt, x, &w.ls.l[x], "inheritance"); } }
        for x in Bits(touched & !w.ls.known) { if d - s.deg[x] as usize >= 2 { pair_table(c, s, w, x, unt, rp, touched, t0); } }
        for x in Bits(touched) { if d - s.deg[x] as usize == 1 { untested &= !bit(x); } } // single edges were just tested
        // an untouched vertex as the middle of a path: exact for touched ends, other untouched ends assumed possible
        if t0 < Z {
            let cx = s.cand[t0] & touched; let l: Vec<usize> = Bits(cx).collect(); let mut row = [0u64; N];
            for i in 0..l.len() { for j in 0..i { if pair_ok(c, s, w, t0, l[i], l[j]) { row[l[i]] |= bit(l[j]); row[l[j]] |= bit(l[i]); } } }
            for u in Bits(rp) { for &y in &l { w.ls.pt[u][y] = row[y] | (rp & !bit(u)); } for t in Bits(rp & !bit(u)) { w.ls.pt[u][t] = cx | (rp & !bit(u) & !bit(t)); } }
        }
        let hi = if rp != 0 { 63 - rp.leading_zeros() as usize } else { Z };
        // ---- fixpoint: supports of uncovered pairs <-> star lists (the graph does not change in here).
        // Vertices are handled one after the other, each with the latest candidates, pair tables and demands.
        let mut tried = 0u64; // wide vertices whose list was attempted in this pass
        // vertices u whose supports are examined; one untouched vertex outside every canonical star stands for all
        let look_u = c.all & !unt | if nunt > 4 { bit(hi) } else { rp };
        for x in Bits(touched) { if d - s.deg[x] as usize >= 2 {
            let cx = s.cand[x];
            if w.ls.known >> x & 1 == 1 { if w.ls.stale >> x & 1 == 1 { w.ls.pairs(x, cx, unt, rp); } }
            else { for y in Bits(cx & act) { w.ls.pt[x][y] &= cx; } }
        } }
        w.ls.stale = 0;
        for v in w.dem.iter_mut() { v.clear(); } // demands stay valid as long as the graph does not change
        w.acc = [!0; N]; // acc[x]: vertices whose candidates or pair table changed since the rows rs[x][..] were computed
        let mut fd = !0u64; // the same for far[..]
        let mut full = touched; // lists to be checked against all demands, not only against changed rows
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
                let bx = bit(x); seen |= bx;
                // ---- every uncovered pair x,u needs a supporting path of length <=3
                let un = look_u & !w.b3[x] & !bx; let mut need = if c.fault == 7 && un == 0 { w.oneed[x] } else { 0 }; // (fault 7: a mistake I really made once, demands left over from another state)
                if un != 0 {
                    // over present neighbours t of x, never returning to x: one, twice = u served by >=1, >=2 of them
                    let (mut one, mut twice) = (0u64, 0u64);
                    for t in Bits(s.adj[x]) { let mut q = if act >> t & 1 == 1 { w.far[t] } else { 0 }; for m in Bits(s.adj[t] & !bx) { q |= s.cand[m]; } twice |= one & q; one |= q; }
                    let u0 = un & !one; let u1 = un & one & !twice; need = u0;
                    if u0 | u1 != 0 {
                        // over new neighbours t of x: rs[x][t] = everything t would bring within reach
                        let mut any = 0u64; let ac = w.acc[x]; w.acc[x] = 0;
                        for t in Bits(s.cand[x] & act) {
                            let two = (s.deg[t] as usize) + 1 < d; let p = if two { w.ls.pt[t][x] & s.cand[t] } else { 0 };
                            if ac & (bit(t) | s.adj[t] | p) != 0 {
                                let mut q = bit(t) | w.b2[t] | p; for m in Bits(s.adj[t]) { q |= s.cand[m]; }
                                for m in Bits(p) { q |= s.adj[m]; if (s.deg[m] as usize) + 1 < d { q |= w.ls.pt[m][t] & s.cand[m]; } }
                                w.rs[x][t] = q;
                            }
                            any |= w.rs[x][t];
                        }
                        if u0 & !any != 0 { w.hot = x; dead!(s, w, 3, "pair without support"); }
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
                                if !dm.iter().any(|&h| h & !gc == 0) { dm.retain(|&h| gc & !h != 0); dm.push(gc); full |= bit(sv); if seen >> sv & 1 == 1 { again = true; } }
                            } else if gc == 0 { forced.push((low(ga), u)); }
                        }
                    }
                }
                if touched & bx == 0 { continue; }
                // ---- the list of x: candidates in no star go, edges in every star are forced
                let m = d - s.deg[x] as usize; let cx = s.cand[x]; let mut chg = 0u64;
                if w.ls.known & bx == 0 {
                    // wide: build the list once the demands make it short enough
                    if tried & bx == 0 {
                        tried |= bx; let old = w.dem[x].len();
                        for u in Bits(need) { let mut h = 0; for t in Bits(cx & act) { if w.rs[x][t] >> u & 1 == 1 { h |= bit(t); } } w.dem[x].push(h); }
                        if let Some(mut l) = gen_list(c, s, w, x, unt, t0, c.wide) {
                            if c.fault == 4 && l.len() > 3 { l.pop(); }
                            check_star_list(s, unt, x, &l, "list making");
                            w.ls.l[x] = l; w.ls.known |= bx; full |= bx; chg |= bx;
                            if m >= 2 { w.ls.pairs(x, cx, unt, rp); }
                        } else { w.dem[x].truncate(old); }
                    }
                    if w.ls.known & bx == 0 && m >= 2 { for y in Bits(cx & touched) { if w.ls.pt[x][y] & s.cand[x] == 0 { s.drop_c(x, y); chg |= bx | bit(y); } else { w.ls.pt[x][y] &= s.cand[x]; } } }
                }
                if w.ls.known & bx != 0 {
                    // which rows changed on the needed vertices since the last time?
                    let all = full & bx != 0 || need != w.oneed[x]; let mut tc = 0u64;
                    if need != 0 { let (row, old) = (&w.rs[x], &mut w.orow[x]); for t in Bits(cx & act) { let q = row[t] & need; if q != old[t] { tc |= bit(t); old[t] = q; } } }
                    if all || tc != 0 || cx != w.ocx[x] {
                        full &= !bx; w.oneed[x] = need;
                        let (_, ch, un, ic) = {
                            let row = &w.rs[x]; let dm = &w.dem[x]; let tc = if all { !0 } else { tc };
                            w.ls.shrink(x, m, cx, unt, rp, |q| {
                                if q & !cx != 0 { return false; }
                                if q & tc == 0 { return true; }
                                if need != 0 { let mut g = 0; let mut k = q; while k != 0 { g |= row[k.trailing_zeros() as usize & 63]; k &= k - 1; } if need & !g != 0 { return false; } }
                                !all || dm.iter().all(|&h| h & q != 0)
                            })
                        };
                        check_star_list(s, unt, x, &w.ls.l[x], "demands");
                        if w.ls.l[x].is_empty() { w.hot = x; dead!(s, w, 4, "no admissible star"); }
                        if ch { chg |= bx; }
                        for y in Bits(cx & !un & !unt) { s.drop_c(x, y); chg |= bx | bit(y); }
                        if cx & unt != 0 && un & unt == 0 { for t in Bits(cx & unt) { s.drop_c(x, t); } chg |= bx | rp; }
                        for y in Bits(ic & !unt) { forced.push((x, y)); }
                        if ic & unt != 0 { wlog = Some((x, ic & unt)); } // k untouched ones in every star: take the k lowest
                        w.ocx[x] = s.cand[x];
                    }
                }
                if chg != 0 { again = true; fd |= chg; for v in w.acc.iter_mut() { *v |= chg; } }
            }
            if !forced.is_empty() {
                for (a, b) in forced { if s.adj[a] >> b & 1 == 1 { continue; } if s.cand[a] >> b & 1 == 0 { dead!(s, w, 5, "forced edge impossible"); } s.link(d, a, b); }
                continue 'edges;
            }
            if let Some((x, q)) = wlog { for t in Bits(q) { s.link(d, x, t); } continue 'edges; }
            for x in Bits(unt) { if (pc(s.cand[x]) as usize) < d { dead!(s, w, 2, "too few candidates"); } }
            if again { continue; }
            // ---- nothing left for the bit rules: test stars exactly, shortest lists first, and return to the
            // bit rules as soon as something changed. Very long lists are left as they are (always safe).
            let mut ord: Vec<(usize, usize)> = Bits(untested & w.ls.known).map(|x| (w.ls.l[x].len(), x)).collect(); ord.sort_unstable();
            let mut spent = 0;
            for (len, x) in ord {
                if len > exact { break; }
                if again && spent > 150 { break; }
                untested &= !bit(x); spent += len;
                let l = std::mem::take(&mut w.ls.l[x]); let mut good: Vec<bool> = std::mem::take(&mut w.good); good.clear();
                for &q in &l { let g = star_ok(c, s, w, x, q, unt, t0); good.push(g); }
                w.ls.l[x] = l; let mut i = 0; let cx = s.cand[x];
                let (gone, ch, _, _) = w.ls.shrink(x, d - s.deg[x] as usize, cx, unt, rp, |_| { i += 1; good[i - 1] });
                w.good = good;
                check_star_list(s, unt, x, &w.ls.l[x], "exact test");
                if gone { again = true; full |= bit(x); } if ch { fd |= bit(x); for v in w.acc.iter_mut() { *v |= bit(x); } }
                if w.ls.l[x].is_empty() { dead!(s, w, 4, "no admissible star (exact)"); }
            }
            if !again { return V::Open; }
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
fn base_cfg(n: usize, d: usize) -> Cfg { Cfg { n, d, f: (moore(d) - n) as u8, all: bit(n) - 1, girth: 3, kmax: 255, look: 1, xkid: 9000, rule: 0, stop: 1, exact: 9000, wide: 9000, slow: false, fault: 0 } }
// limits hold for a partial graph?
fn legal(c: &Cfg, a: &[u64]) -> bool {
    let s = St::from_adj(c, a); let mut w = Work::new(); w.load(c, &s);
    if !w.eval(c, true) { return false; }
    let mut p = 0; for v in 0..c.n { if c.girth >= 5 && pc(w.t2[v]) as i32 != 1 + s.deg[v] as i32 + w.ts[v] { return false; } p = p.max(w.pent(v)); }
    !(c.girth >= 5 && c.kmax < 255 && p > c.kmax as u32) && !(c.girth >= 6 && p > 0)
}
fn cases(n: usize, d: usize) -> Vec<Case> {
    let mut v = vec![]; let b = base_cfg(n, d); let f = b.f as usize;
    // a triangle costs 2d at each of its vertices, a 4-cycle d+1
    if f >= 2 * d { let mut a = vec![0u64; n]; edge(&mut a, 0, 1); edge(&mut a, 1, 2); edge(&mut a, 0, 2); for i in 3..=d { if i < n { edge(&mut a, 0, i); } } v.push(Case { name: "c3".into(), cfg: b.clone(), start: vec![a] }); }
    if f >= d + 1 && n > d + 1 { let mut a = vec![0u64; n]; edge(&mut a, 0, 1); edge(&mut a, 1, 2); edge(&mut a, 2, 3); edge(&mut a, 3, 0); for i in 4..=d + 1 { edge(&mut a, 0, i); } v.push(Case { name: "c4".into(), cfg: Cfg { girth: 4, ..b.clone() }, start: vec![a] }); }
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
            if !lev.is_empty() { v.push(Case { name: format!("p{}", k), cfg: c, start: lev }); }
        }
    }
    v
}

// ---------- search ----------
fn add_star(c: &Cfg, s: &St, x: usize, st: u64) -> St { let mut k = s.clone(); for y in Bits(st) { k.link(c.d, x, y); } k }
// expand one state: children that must be kept, and finished graphs
fn expand(c: &Cfg, mut s: St, w: &mut Work, sols: &mut Vec<Vec<u64>>) -> Vec<St> {
    let mut base = Lists::new(); let mut last = Lists::new();
    w.ls.reset(&s, s.untouched(c));
    loop {
        match close(c, &mut s, w, None) { V::Dead => return vec![], V::Solved => { sols.push(s.adj[..c.n].to_vec()); return vec![]; } V::Open => {} }
        let unt = s.untouched(c);
        base.copy_from(&w.ls);
        let mut ord: Vec<(usize, usize)> = vec![];
        let key = |len: usize, x: usize| if c.rule & 2 == 0 { len } else { ((len as f64).ln() / (c.d - s.deg[x] as usize) as f64 * 1e6) as usize };
        for x in Bits(base.known) { ord.push((key(base.l[x].len(), x), x)); }
        if ord.is_empty() {
            // only wide vertices: write one list out in full (its data in w still belong to this state)
            let x = match (0..c.n).filter(|&x| s.deg[x] > 0 && (s.deg[x] as usize) < c.d).min_by_key(|&x| pc(s.cand[x])) { Some(x) => x, None => panic!("no touched unsaturated vertex left: the graph is disconnected") };
            let l = gen_list(c, &s, w, x, unt, if unt != 0 { low(unt) } else { Z }, usize::MAX).unwrap();
            check_star_list(&s, unt, x, &l, "full list"); ord.push((l.len(), x)); base.l[x] = l; base.known |= bit(x); base.stale |= bit(x);
        }
        ord.sort_unstable(); ord.truncate(c.look.max(1));
        let mut cl0 = [0u64; N]; for v in 0..c.n { cl0[v] = 1 + s.deg[v] as u64; } refine(c.n, &s.adj[..c.n], &mut cl0); // symmetry classes, nothing numbered
        let mut best: Option<(f64, Vec<St>, Vec<Vec<u64>>)> = None; let e0 = edges(&s.adj[..c.n]) as f64;
        for &(_, x) in &ord {
            let mut kids = vec![]; let mut done = vec![];
            let lim = if c.rule & 1 == 0 { best.as_ref().map_or(usize::MAX, |b| b.0 as usize) } else { usize::MAX };
            // stars that differ by a symmetry of the state fixing x give isomorphic children: keep one of them
            let mut cl = cl0; cl[x] = mix(cl[x] ^ 0x77); refine(c.n, &s.adj[..c.n], &mut cl);
            let tc: Vec<u64> = Bits(c.all & !unt & !bit(x)).map(|v| cl[v]).collect(); let sym = s.truth.is_none() && tc.len() > 1 && distinct(&tc) < tc.len();
            let mut twins: HashMap<u64, Vec<(Vec<u64>, [u64; N])>> = HashMap::new();
            for &q in &base.l[x] {
                if sym {
                    let mut key = pc(q & unt) as u64; for y in Bits(q & !unt) { key = key.wrapping_add(mix(cl[y])); }
                    let k = add_star(c, &s, x, q).adj[..c.n].to_vec(); let (ck, _) = colour0(c.n, &k); let e = twins.entry(key).or_default();
                    if e.iter().any(|(g, cg)| { let mut bu = 100; iso(c.n, &k, &ck, g, cg, &mut bu) == Some(true) }) { continue; }
                    e.push((k, ck));
                }
                let hit = s.truth.is_some() && matches_truth(&s, unt, x, q);
                let mut k = if hit { add_star(c, &s, x, q) } else { let t = St { truth: None, ..s.clone() }; add_star(c, &t, x, q) };
                match close(c, &mut k, w, Some(&base)) { V::Dead => {} V::Solved => done.push(k.adj[..c.n].to_vec()), V::Open => { kids.push(k); if kids.len() == 1 { last.copy_from(&w.ls); } } }
                if kids.len() + done.len() >= lim { break; }
            }
            let t = kids.len() + done.len();
            let score = if t == 0 { -1.0 } else if c.rule & 1 == 0 { t as f64 } else { (t as f64).ln() / (kids.iter().map(|k| edges(&k.adj[..c.n]) as f64 - e0).sum::<f64>() / t as f64).max(1.0) };
            if best.as_ref().map_or(true, |b| score < b.0) { best = Some((score, kids, done)); }
            if t <= c.stop.max(1) { break; }
        }
        let (_, mut kids, done) = best.unwrap();
        if kids.len() == 1 && done.is_empty() { s = kids.pop().unwrap(); w.ls.copy_from(&last); continue; }
        sols.extend(done);
        return kids;
    }
}
fn edges(a: &[u64]) -> usize { a.iter().map(|x| pc(*x) as usize).sum::<usize>() / 2 }

// ---------- states waiting for expansion ----------
// All states with e edges in one shard: 2e bytes each (the edges), chained by hash.
struct Level { e: usize, g: Vec<u8>, hs: Vec<u64>, next: Vec<u32>, h: HashMap<u64, u32> }
fn pack(n: usize, adj: &[u64], out: &mut Vec<u8>) { for x in 0..n { for y in Bits(adj[x] & !(bit(x) | (bit(x) - 1))) { out.push(x as u8); out.push(y as u8); } } }
fn unpack(b: &[u8]) -> [u64; N] { let mut a = [0u64; N]; for p in b.chunks_exact(2) { a[p[0] as usize] |= bit(p[1] as usize); a[p[1] as usize] |= bit(p[0] as usize); } a }
impl Level {
    fn new(e: usize) -> Level { Level { e, g: vec![], hs: vec![], next: vec![], h: HashMap::new() } }
    fn push(&mut self, bytes: &[u8], hash: u64) { let k = self.hs.len() as u32; let old = self.h.insert(hash, k); self.next.push(old.unwrap_or(u32::MAX)); self.hs.push(hash); self.g.extend_from_slice(bytes); }
    // false if an isomorphic state is already here (shown by an explicit relabelling)
    fn insert(&mut self, n: usize, adj: &[u64], col: &([u64; N], u64), budget: i64, unsure: &mut u64) -> bool {
        let mut i = self.h.get(&col.1).cloned().unwrap_or(u32::MAX); let w = 2 * self.e;
        while i != u32::MAX {
            let b = unpack(&self.g[i as usize * w..(i as usize + 1) * w]); let (cb, _) = colour0(n, &b[..n]); let mut bu = budget;
            match iso(n, adj, &col.0, &b[..n], &cb, &mut bu) { Some(true) => return false, None => *unsure += 1, _ => {} }
            i = self.next[i as usize];
        }
        let mut v = Vec::with_capacity(w); pack(n, adj, &mut v); assert!(v.len() == w); self.push(&v, col.1);
        true
    }
}
const SH: usize = 64;
type Shards = Vec<Mutex<BTreeMap<usize, Level>>>;
fn weak_hash(n: usize, adj: &[u64]) -> u64 { let mut h = 0u64; for v in 0..n { let mut q = 0u64; for y in Bits(adj[v]) { q = q.wrapping_add(mix(pc(adj[y]) as u64 + 7)); } h = h.wrapping_add(mix(q ^ pc(adj[v]) as u64)); } h }
fn put(n: usize, sh: &Shards, adj: &[u64], budget: i64, fault: u32) -> (bool, u64) {
    let e = edges(&adj[..n]); let mut u = 0;
    if fault == 3 { // deliberate fault: merge states that only agree in the degrees of vertices and their neighbours
        let h = weak_hash(n, adj); let mut m = sh[h as usize % SH].lock().unwrap(); let l = m.entry(e).or_insert_with(|| Level::new(e)); if l.h.contains_key(&h) { return (false, 0); }
        let mut v = vec![]; pack(n, adj, &mut v); l.push(&v, h); return (true, 0);
    }
    let col = colour0(n, &adj[..n]); let mut m = sh[(col.1 >> 40) as usize % SH].lock().unwrap(); let l = m.entry(e).or_insert_with(|| Level::new(e));
    let r = l.insert(n, &adj[..n], &col, budget, &mut u); (r, u)
}

#[derive(Default, Clone)]
struct Out { sols: Vec<Vec<u64>>, classes: u64, closures: u64, secs: f64, cpu: f64, unsure: u64, kids: u64, complete: bool }
// everything needed to go on after an interruption: counters, solutions, the rest of the present level, all later levels
fn save(path: &str, key: &str, o: &Out, n: usize, e: usize, cur: &[u8], sh: &Shards) {
    let tmp = format!("{}.tmp", path);
    { let mut f = std::io::BufWriter::with_capacity(1 << 20, std::fs::File::create(&tmp).unwrap());
      let w64 = |f: &mut std::io::BufWriter<std::fs::File>, x: u64| f.write_all(&x.to_le_bytes()).unwrap();
      w64(&mut f, 0x7374617263683031); w64(&mut f, key.len() as u64); f.write_all(key.as_bytes()).unwrap();
      for x in [o.classes, o.closures, o.secs.to_bits(), o.cpu.to_bits(), o.unsure, o.kids, o.sols.len() as u64] { w64(&mut f, x); }
      for a in &o.sols { for v in 0..n { w64(&mut f, a[v]); } }
      w64(&mut f, e as u64); w64(&mut f, cur.len() as u64); f.write_all(cur).unwrap();
      for s in sh { let m = s.lock().unwrap(); for l in m.values() { w64(&mut f, l.e as u64); w64(&mut f, l.hs.len() as u64); for h in &l.hs { w64(&mut f, *h); } f.write_all(&l.g).unwrap(); } }
      w64(&mut f, u64::MAX); f.flush().unwrap(); f.get_ref().sync_all().unwrap(); }
    std::fs::rename(&tmp, path).unwrap();
}
fn load(path: &str, key: &str, n: usize, fault: u32) -> Option<(Out, usize, Vec<u8>, Shards)> {
    let d = std::fs::read(path).ok()?; let mut p = 0; let r64 = |p: &mut usize| { let x = u64::from_le_bytes(d[*p..*p + 8].try_into().unwrap()); *p += 8; x };
    assert!(r64(&mut p) == 0x7374617263683031, "not a checkpoint"); let k = r64(&mut p) as usize; let ks = String::from_utf8(d[p..p + k].to_vec()).unwrap(); p += k; assert!(ks == key, "checkpoint of another run: {} / {}", ks, key);
    let mut o = Out::default(); o.classes = r64(&mut p); o.closures = r64(&mut p); o.secs = f64::from_bits(r64(&mut p)); o.cpu = f64::from_bits(r64(&mut p)); o.unsure = r64(&mut p); o.kids = r64(&mut p); let q = r64(&mut p);
    for _ in 0..q { o.sols.push((0..n).map(|_| r64(&mut p)).collect()); }
    let e = r64(&mut p) as usize; let l = r64(&mut p) as usize; let cur = d[p..p + l].to_vec(); p += l;
    let sh: Shards = (0..SH).map(|_| Mutex::new(BTreeMap::new())).collect();
    loop {
        let e = r64(&mut p); if e == u64::MAX { break; } let e = e as usize; let m = r64(&mut p) as usize; let hs: Vec<u64> = (0..m).map(|_| r64(&mut p)).collect();
        for i in 0..m { let b = &d[p + i * 2 * e..p + (i + 1) * 2 * e]; let k = if fault == 3 { hs[i] as usize } else { (hs[i] >> 40) as usize } % SH; sh[k].lock().unwrap().entry(e).or_insert_with(|| Level::new(e)).push(b, hs[i]); }
        p += m * 2 * e;
    }
    Some((o, e, cur, sh))
}
struct Run<'a> { threads: usize, verbose: bool, maxcls: u64, ck: &'a str, every: f64, chunk: usize, stop_after: u64 }
fn search(cs: &Case, r: &Run) -> Out {
    let c = &cs.cfg; let n = c.n; let t0 = Instant::now(); let cp0 = cpu(); let verbose = r.verbose;
    let key = format!("{} {} {:?}", cs.name, cs.start.len(), c);
    if verbose { println!("settings: case {} with {} start graph(s), {:?}", cs.name, cs.start.len(), c); }
    let mut o = Out::default(); let mut sh: Shards = (0..SH).map(|_| Mutex::new(BTreeMap::new())).collect(); let mut cur: Vec<u8> = vec![]; let mut e = 0;
    let old = if r.ck.is_empty() { None } else { load(r.ck, &key, n, c.fault) };
    match old {
        Some((a, b, d, f)) => { o = a; e = b; cur = d; sh = f; println!("RESUME {} at {} edges: classes={} waiting here {} solutions so far {}", cs.name, e, o.classes, if e > 0 { cur.len() / (2 * e) } else { 0 }, o.sols.len()); std::io::stdout().flush().ok(); }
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
            for s in &sh { if let Some(l) = s.lock().unwrap().remove(&e) { cur.extend_from_slice(&l.g); } }
            if verbose { let w: usize = sh.iter().map(|s| s.lock().unwrap().values().map(|l| l.hs.len()).sum::<usize>()).sum(); println!("  {} edges={} states={} waiting={} classes={} closures={} t={:.0}s cpu={:.0}s", cs.name, e, cur.len() / (2 * e), w, cls.load(Ordering::Relaxed), clo.load(Ordering::Relaxed), secs0 + t0.elapsed().as_secs_f64(), cpu0 + cpu() - cp0); std::io::stdout().flush().ok(); }
        }
        let w = 2 * e; let tot = cur.len() / w; let m = tot.min(r.chunk);
        if cls.load(Ordering::Relaxed) + m as u64 > r.maxcls { complete = false; break 'levels; }
        let part = cur.split_off((tot - m) * w); let next = AtomicUsize::new(0);
        std::thread::scope(|sc| { for _ in 0..r.threads.min(m) { sc.spawn(|| {
            let mut wk = Work::new();
            loop {
                let i = next.fetch_add(1, Ordering::Relaxed); if i >= m { break; }
                let s = St::from_adj(c, &unpack(&part[i * w..(i + 1) * w])[..n]); let mut fin = vec![];
                let kids = expand(c, s, &mut wk, &mut fin);
                cls.fetch_add(1, Ordering::Relaxed); kid.fetch_add(kids.len() as u64, Ordering::Relaxed);
                if !fin.is_empty() { let mut p = sols.lock().unwrap(); for a in &fin { if !bfs_ok(n, c.d, a) { panic!("engine reported a non-solution"); } if p.insert(n, a, i64::MAX) && n >= 42 { println!("SOLUTION {} {} {:?}", n, c.d, a); } } }
                for k in kids { assert!(edges(&k.adj[..n]) > e); let (_, u) = put(n, &sh, &k.adj, 3000, c.fault); if u > 0 { uns.fetch_add(u, Ordering::Relaxed); } }
            }
            clo.fetch_add(wk.closures, Ordering::Relaxed);
        }); } });
        fresh += m as u64;
        let ends = r.stop_after > 0 && fresh >= r.stop_after; // test option: stop as if the computer had been switched off
        if !r.ck.is_empty() && (last.elapsed().as_secs_f64() > r.every || ends) {
            { let p = sols.lock().unwrap(); o.sols = (0..p.len(n)).map(|i| p.get(n, i).to_vec()).collect(); }
            o.classes = cls.load(Ordering::Relaxed); o.closures = clo.load(Ordering::Relaxed); o.unsure = uns.load(Ordering::Relaxed); o.kids = kid.load(Ordering::Relaxed); o.secs = secs0 + t0.elapsed().as_secs_f64(); o.cpu = cpu0 + cpu() - cp0;
            save(r.ck, &key, &o, n, e, &cur, &sh); last = Instant::now();
            if verbose { println!("    checkpoint: edges={} left here {} of {} classes={} t={:.0}s cpu={:.0}s", e, cur.len() / w, tot, o.classes, o.secs, o.cpu); std::io::stdout().flush().ok(); }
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
    let only: String = arg(a, "case", String::new()); let th: usize = arg(a, "threads", 1); let look: usize = arg(a, "look", 1); let fault: u32 = arg(a, "fault", 0); let exact: usize = arg(a, "exact", 9000); let wide: usize = arg(a, "wide", 9000); let mx: u64 = arg(a, "max", u64::MAX); let quiet: u32 = arg(a, "quiet", 0);
    let t0 = Instant::now(); let mut tot = 0; let mut cl = 0; let mut by = vec![]; let mut comp = true; let mut uns = 0;
    for mut cs in cases(n, d) {
        if !only.is_empty() && !only.split(',').any(|x| x == cs.name) { continue; }
        cs.cfg.look = look; cs.cfg.xkid = arg(a, "xkid", 9000); cs.cfg.rule = arg(a, "rule", 0); cs.cfg.stop = arg(a, "stop", 1); cs.cfg.fault = fault; cs.cfg.exact = exact; cs.cfg.wide = wide; cs.cfg.slow = arg(a, "slow", 0u32) == 1;
        if fault == 6 && cs.start.len() > 1 { cs.start.pop(); }
        if fault == 1 { cs.cfg.f -= 1; }
        let ck: String = arg(a, "ck", String::new()); let ck = if ck.is_empty() { ck } else { format!("{}/n{}_{}.ck", ck, n, cs.name) };
        let o = search(&cs, &Run { threads: th, verbose: quiet == 0, maxcls: mx, ck: &ck, every: arg(a, "every", 300.0), chunk: arg(a, "chunk", 20000), stop_after: arg(a, "stopafter", 0) });
        if arg(a, "show", 0u32) == 1 { for (i, g) in o.sols.iter().enumerate() { let (gi, pm, _) = facts(n, g); println!("GRAPH {} of {}: n={} d={} girth {} most pentagons at a vertex {}", i + 1, o.sols.len(), n, d, if gi == 6 { ">=6".to_string() } else { gi.to_string() }, pm); for v in 0..n { println!("  {}: {:?}", v, Bits(g[v]).collect::<Vec<_>>()); } } }
        println!("CASE n={} d={} {}: starts={} classes={} closures={} solutions={} unsure={} complete={} time={:.1}s cpu={:.1}s", n, d, cs.name, cs.start.len(), o.classes, o.closures, o.sols.len(), o.unsure, o.complete, o.secs, o.cpu);
        if !o.sols.is_empty() { by.push(format!("{}:{}", cs.name, o.sols.len())); }
        tot += o.sols.len(); cl += o.classes; comp &= o.complete; uns += o.unsure;
    }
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
        let mut fin = vec![]; let kids = expand(c, s, w, &mut fin); depth += 1;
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
            let mut c = cfg_for(k, *g, *m); c.fault = fault; if fault == 1 { let mut x = Work::new(); x.load(&c, &St::from_adj(&c, &b)); x.eval(&c, true); c.f = x.tr[..k.n].iter().max().unwrap() - 1; }
            // options that change which rules run, never what is found
            c.look = 1 + r.below(4); c.exact = [0, 20, 400, 100000][r.below(4)]; c.wide = [10, 100, 1000, 9000][r.below(4)]; c.xkid = [0, 100, 9000][r.below(3)]; c.rule = r.below(2) as u32; c.stop = 1 + r.below(3); c.slow = r.below(8) == 0;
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
            // counting formulas on the shown part (girth >=5 only)
            if c.girth >= 5 { formula_test(&c, &e, &mut w, &mut r, tot, fails); }
        }
        tot[7].fetch_add(w.closures, Ordering::Relaxed);
    }); } });
    let q = |i: usize| tot[i].load(Ordering::Relaxed); let f = fails.into_inner().unwrap(); let nf: u64 = f.values().sum();
    println!("TEST seed={} fault={}: single closures {}, descents {} ({} expansions), closures in all {}, formula checks: edges {} stars {} (accepted {}), FAILURES {} {:?} time={:.0}s", seed, fault, q(0), q(1), q(2), q(7), q(3), q(4), q(5), nf, f, t0.elapsed().as_secs_f64());
}
// single5 / star5 against adding the edges and counting from scratch, with random limits so that both answers occur
fn formula_test(c0: &Cfg, e: &[u64], w: &mut Work, r: &mut Rng, tot: &[AtomicU64; 8], fails: &Mutex<BTreeMap<String, u64>>) {
    let mut c = c0.clone(); c.slow = false; c.f = 60;
    let s = St::from_adj(&c, e); w.load(&c, &s); w.eval(&c, true);
    let mx = *w.tr[..c.n].iter().max().unwrap(); c.f = mx + r.below(6) as u8;
    if c.girth == 5 { let mp = (0..c.n).map(|v| w.pent(v)).max().unwrap(); c.kmax = if r.below(3) == 0 { 255 } else { (mp + r.below(3) as u32) as u8 }; }
    w.b2 = w.t2; w.r = w.tr; for v in c.n..N { w.r[v] = 0; } w.base5(&c); let (b2, b3, rr, s2, sl, p) = (w.b2, w.b3, w.r, w.s2, w.sl, w.p);
    let free: Vec<usize> = (0..c.n).filter(|&v| (s.deg[v] as usize) < c.d).collect(); if free.len() < 2 { return; }
    let bad = |what: &str| { *fails.lock().unwrap().entry(format!("TESTFAIL formula: {}", what)).or_insert(0) += 1; };
    for _ in 0..30 {
        let x = free[r.below(free.len())]; let m = c.d - s.deg[x] as usize; let want = 1 + r.below(m.min(3)); let mut ys: Vec<u8> = vec![];
        for _ in 0..40 { if ys.len() == want { break; } let y = free[r.below(free.len())]; if y == x || b3[x] >> y & 1 == 1 || (c.girth == 6 && b2[x] & b2[y] != 0) || ys.iter().any(|&z| z as usize == y || cyc(&c, &s, w, z as usize, y)) { continue; } ys.push(y as u8); }
        if ys.is_empty() { continue; }
        // plain count of the enlarged graph
        let mut e2 = e.to_vec(); for &y in &ys { edge(&mut e2, x, y as usize); }
        let (rs, ps) = plain(c.n, &e2); let ok = rs.iter().all(|&q| q <= c.f as usize) && (c.kmax == 255 || 2 * (c.kmax as usize + 1) > c.f as usize || ps.iter().all(|&q| q <= c.kmax as usize));
        if ys.len() == 1 {
            tot[3].fetch_add(1, Ordering::Relaxed);
            match w.single5(&c, x, ys[0] as usize) { Some(v) => { if !ok { bad("edge accepted wrongly"); } if (0..c.n).any(|i| rr[i] as usize + v[i] as usize != rs[i]) { bad("edge increments"); } } None => if ok { bad("edge refused wrongly") } }
        }
        tot[4].fetch_add(1, Ordering::Relaxed); if ok { tot[5].fetch_add(1, Ordering::Relaxed); }
        if w.star5(&c, x, &ys) != ok { bad(if ok { "star refused wrongly" } else { "star accepted wrongly" }); }
        let mut c2 = c.clone(); c2.slow = true; if w.fits(&c2, x, &ys) != ok { bad("general evaluator"); }
        w.b2 = b2; w.b3 = b3; w.r = rr; w.s2 = s2; w.sl = sl; w.p = p;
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
    let known = read_known(&a[0]); let secs: f64 = a[1].parse().unwrap(); let seed: u64 = a[2].parse().unwrap(); let fault: u32 = arg(a, "fault", 0); let show: usize = arg(a, "show", 500); let nmin: usize = arg(a, "nmin", 0); let nmax: usize = arg(a, "nmax", 99); let mx: u64 = arg(a, "max", 3000); let th: usize = arg(a, "threads", 1);
    let mut r = Rng(seed); let t0 = Instant::now(); let ids: Vec<usize> = (0..known.len()).filter(|&i| known[i].n >= nmin && known[i].n <= nmax).collect(); let info: Vec<(u8, usize, Vec<usize>)> = known.iter().map(|k| facts(k.n, &k.a)).collect();
    let (mut runs, mut found, mut lost, mut cut, mut cls, mut sols, mut big) = (0, 0, 0, 0, 0u64, 0, 0u64); let mut per: BTreeMap<(usize, usize), (u64, u64, u64)> = BTreeMap::new();
    while t0.elapsed().as_secs_f64() < secs {
        let i = ids[r.below(ids.len())]; let k = &known[i]; let (g, m, p) = &info[i];
        // start as the real search does: a root with the most pentagons (or on a short cycle) with its 2-ball, then random edges on top
        let root = (0..k.n).filter(|&v| *g != 5 || p[v] == *m).nth(0).unwrap(); let mut e = vec![0u64; k.n]; for x in Bits(k.a[root] | bit(root)) { for y in Bits(k.a[x]) { edge(&mut e, x, y); } }
        for x in 0..k.n { for y in Bits(k.a[x]) { if y < x && r.below(1000) < show { edge(&mut e, x, y); } } }
        let q = shuffled(k.n, &mut r); let (b, e) = (relabel(k.n, &k.a, &q), relabel(k.n, &e, &q));
        let mut c = cfg_for(k, *g, *m); c.fault = fault; if fault == 1 { c.f -= 1; }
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

fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    match a.get(0).map(|s| s.as_str()) {
        Some("run") => cmd_run(&a[1..]),
        Some("test") => cmd_test(&a[1..]),
        Some("plant") => cmd_plant(&a[1..]),
        _ => println!("usage: star run n d [case=] [threads=] [look=]"),
    }
}
