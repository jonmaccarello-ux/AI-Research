// w25.rs = w24.rs with an AVX2 star test. w24.rs - w21.rs, faster, same rules and the same search tree (with one thread the numbers of classes and nodes are identical):
//   single-edge effects from bit masks where neither end is on a triangle or 4-cycle, demands found with set unions, met demands kept as
//   bit masks during a star search, no copying of the pair memory, listing of completions stops once a vertex cannot be among the best LOOK.
// w21.rs - w20.rs with one repair and two time savers.  Repair: every demand is made symmetric in the untouched vertices (an R7 demand could
//   contain one of them and not its equals; `rec` lists a set only in the form that uses the lowest ones, so if the list of demands had been full
//   and the lower copy dropped, a completion could have been missed; measured: it never happened).  Time: the second look-ahead vertex is
//   abandoned as soon as it cannot win; star consistency starts with the vertices that have the least room.
// w20.rs - w19.rs (same rules) plus splitting of one long run into independent parts:  CUT=e SAVE=file  expands every state with fewer
//   than e edges and writes all waiting states (with a check sum) to the file;  FROM=file PART=i/m  searches completely from the states
//   number i, i+m, i+2m, .. of the file.  The case is finished when the first run and all m parts are.
// w19.rs - w18.rs plus typed runs, case pkt.  The type of a full vertex v is an isomorphism invariant of the union of its k pentagons
//   (function sig).  With the types in any fixed order t1, t2, ... run i starts from a root of type ti and forbids every full vertex of
//   an earlier type; a graph is found from a full vertex of the first type it has.  ORDER=3,0,.. gives the order (default 0,1,2,..),
//   TYPES=a-b restricts to positions a..b of that order.  One RESULT line per type.
// w18.rs - w17.rs with the pentagon cases split the same way. Call a vertex full if it lies on exactly k pentagons (the maximum).
//   pks: exactly one full vertex;  or there are two or more, and with D = the smallest distance between two full vertices:
//   pkd1: D=1;  pkd2: D=2;  pkd3: D=3.  The search starts from a closest pair with all pentagons of both in place and forbids
//   closer pairs.  pk = pks + pkd1 + pkd2 + pkd3 (k>=1; D<=3 because the diameter is).   Waiting states are stored in e+(n+1)/2 bytes.
// w17.rs - w16.rs with the 4-cycle case split up. A triangle-free graph with a 4-cycle is in exactly one of
//   c4s: exactly one 4-cycle (no new edge may close another one);  or it has two or more, and with D = the smallest distance
//   between two different 4-cycles:  m0: D=0 (a vertex on two 4-cycles);  m1: all 4-cycles vertex-disjoint, D=1;
//   m2: D=2;  m3: D=3.  The search starts from a closest pair and forbids any closer pair. c4 = c4s + m0 + m1 + m2 + m3.
// w16.rs - w15.rs, faster (same rules): twins numbered before labelling, star_ok on bit masks, demands in constant time per pair.
// w15.rs - w13.rs with memory in the star tests (same rules): a completion that passed star_ok is not tested again for the same
// graph, and a pair of new neighbours that failed at x is remembered; failure is inherited by every larger graph.
// w13.rs - w12.rs plus R7 (demands passed on to the only neighbour that can serve them); faster bookkeeping (early exit in R1,
// one tested completion supports all its members, supports of the parent state are tried first).
// w12.rs - w11.rs plus R6 (distance demands inside star consistency), also applied to one representative untouched vertex.
// w11.rs - w9.rs with a different choice of branching vertex: the one whose surviving children add the least new work, where a
// child whose class is already stored (at a higher number of edges, so still to be expanded) costs nothing.
// w9.rs - rules of w7.rs; R4 is enforced with one remembered admissible completion per candidate edge (its support), and
// completions are only listed (up to a cap) for choosing the branching vertex.
// w7.rs - exhaustive search for d-regular graphs (d<=4) on n<=48 vertices with diameter <= 3.
// New engine: star consistency + true fail-first branching + isomorph rejection over all states with equally many edges.
//
// Notation: W(v) = # non-backtracking walks of length <=3 from v, r(v) = W(v) - |ball_3(v)|; r never decreases when edges
// are added and must end at exactly f = d^3-d^2+d+1-n. So "r(v) <= f everywhere and d-regular" <=> diameter <= 3.
//
// RULES (each only removes what no completion can contain):
//  R1  candidate edge xy: excluded if it closes a cycle shorter than the case allows, or if the exact increase inc_xy(u)
//      of r(u), or of the pentagon count p(u), breaks a limit at some u.
//  R2  x needs m = d-deg(x) more neighbours: fewer candidates = dead, exactly m = all forced.
//  R3  u and all its neighbours saturated: every w at distance >3 from u needs a new edge into sphere_2(u).
//      u saturated only: every such w must be reachable using candidate edges.
//  R4  star consistency: a completion of x is an m-set S of candidates. Necessary: at every u,
//      r(u) + sum_{y in S} inc_xy(u) + sum_{pairs} extra_x(y,y')(u) <= f   (new walks are disjoint families, covered sets only overlap)
//      and at x itself, exactly, r(x) + sum w2(y) + 2*#adjacent pairs - |union ball_2(y) \ ball_3(x)| <= f; same for pentagons.
//      Candidates in no surviving S are removed (symmetrically), those in every S are forced, no S = dead.
//  R6  demand: w and u at distance >3 now. In the end w has a neighbour s within distance 2 of u. q2(u) = vertices that can still
//      get within distance 2 of u (over edges present or candidate). If no present neighbour of w is in q2(u), the new
//      neighbours of w must include a member of cand(w) & q2(u). None = dead, one = forced; a completion S must meet every demand.
//  R7  x and u at distance >3 and the only possible first step from x is its present neighbour s (no other present or candidate
//      neighbour is in q2(u)): s must end within distance 2 of u. If no present neighbour t of s can become adjacent to u,
//      the new neighbours of s must include u or a possible neighbour of u; if there is no such candidate at s and t is the
//      only possible middle vertex, the edge tu is forced.
//  Untouched (degree 0) vertices are interchangeable: a set S uses the lowest ones; removal treats them as one class;
//  they are never forced individually.
// BRANCHING: the LOOK vertices with fewest sets S are completed for real (each child fully propagated); the one with fewest
//  surviving children is used. No child = dead, one child = continue with it.
// ISOMORPH REJECTION: states are stored by number of edges; all states with the same number are deduplicated by a 128-bit
//  hash of an explicitly relabelled adjacency matrix before any of them is expanded.
//
// Usage: w24 n d case threads [maxstates]     case: p0..p9 (girth>=5, max pentagons at a vertex = k, attained at the root; p0: girth>=6)
//        any5, any4, any3 (girth only), c4 (triangle-free, root on a 4-cycle), c3 (root on a triangle)      env LOOK (default 3), PART=i/m (only start states i mod m)
#![allow(clippy::needless_range_loop)]
use std::collections::{HashMap, HashSet};
use std::convert::TryInto;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

const N: usize = 48;
const L: usize = 2 * N; // lanes: r-values, then pentagon counts
type Adj = [u64; N];
#[derive(Clone, Copy)] #[repr(C, align(32))] struct Vecl([u8; L]);
impl std::ops::Deref for Vecl { type Target = [u8; L]; #[inline(always)] fn deref(&self) -> &[u8; L] { &self.0 } }
impl std::ops::DerefMut for Vecl { #[inline(always)] fn deref_mut(&mut self) -> &mut [u8; L] { &mut self.0 } }
const ZV: Vecl = Vecl([0; L]);
macro_rules! bits { ($m:expr, $i:ident, $b:block) => {{ let mut mm: u64 = $m; while mm != 0 { let $i = mm.trailing_zeros() as usize; mm &= mm - 1; $b } }}; }

#[derive(Clone, Copy)]
struct Cfg { n: usize, d: usize, f: i32, plim: i32, girth: u32, all: u64, q4: u8, q5: u8, nb: usize, ban: [u64; 64] } // q4: 0 no rule on 4-cycles, 1 exactly one, 2 vertex-disjoint, 3 also distance >= 2, 4 also distance >= 3; q5: 0 no rule on full vertices, 1 exactly one, 2 not adjacent, 3 not within distance 2
const MD: usize = 12; // demands kept per vertex (dropping some is safe)
struct Work {
    b1: Adj, b2: Adj, b3: Adj, deg: [u8; N], w2: [u8; N], base: Vecl, lim: Vecl, free: u64, fresh: u64,
    inc: Vec<Vecl>, idx: Vec<[u16; N]>, sup: Vec<Adj>, psup: Vec<Adj>, bad: Vec<Adj>, pbad: Vec<Adj>, sure: Adj, on4: u64, full: u64, nodes: u64, dem: Vec<[u64; MD]>, nd: [usize; N], dm: Vec<[u16; N]>, f0: u64, f1: u64, clean: u64, // dm[x][y]: which demands of x contain y; f0, f1: vertices with room for 0, at most 1 more; clean: on no triangle or 4-cycle
}
impl Work {
    fn new() -> Work { Work { b1: [0; N], b2: [0; N], b3: [0; N], deg: [0; N], w2: [0; N], base: ZV, lim: ZV, free: 0, fresh: 0,
        inc: vec![], idx: vec![[0; N]; N], sup: vec![[0; N]; N], psup: vec![[0; N]; N], bad: vec![[0; N]; N], pbad: vec![[0; N]; N], sure: [0; N], on4: 0, full: 0, nodes: 0, dem: vec![[0; MD]; N], nd: [0; N], dm: vec![[0; N]; N], f0: 0, f1: 0, clean: 0 } }
}
#[inline(always)] fn pc(x: u64) -> u8 { x.count_ones() as u8 }
// bit u = lane at+u is larger than v (all values are far below 128; v may be negative)
#[inline(always)] fn above(s: &Vecl, at: usize, v: i32) -> u64 { use std::arch::x86_64::*; assert!(at + 48 <= L); unsafe { let t = _mm256_set1_epi8(v as i8);
    let p = s.as_ptr().add(at); let lo = _mm256_movemask_epi8(_mm256_cmpgt_epi8(_mm256_loadu_si256(p as *const __m256i), t)) as u32 as u64; let hi = _mm_movemask_epi8(_mm_cmpgt_epi8(_mm_loadu_si128(p.add(32) as *const __m128i), _mm256_castsi256_si128(t))) as u32 as u64; lo | hi << 32 } }
// is some pentagon count in s above its limit?
#[inline(always)] fn over5(s: &Vecl, l: &Vecl) -> bool { let mut t = 0u8; for i in N..L { t |= (s[i] > l[i]) as u8 } t != 0 }
// the vertices that may not be full because v is
#[inline(always)] fn zone(c: &Cfg, w: &Work, v: usize) -> u64 { !(1 << v) & match c.q5 { 0 => 0, 1 => c.all, 2 => w.b1[v], _ => w.b2[v] } }

// type of a full vertex: depends only on the edges inside its second neighbourhood (= its pentagons), so it is final once p(v) = plim
fn sig(a: &Adj, v: usize) -> u64 {
    let mut ch = [0u64; 4]; let mut k = 0; let mut s2 = 0u64; bits!(a[v], b, { ch[k] = a[b] & !(1 << v); s2 |= ch[k]; k += 1; });
    let mut e = [(0usize, 0usize, 0usize, 0usize); 16]; let mut ne = 0; let mut h = 0u64;
    for i in 0..k { let (mut q, mut t) = (0u64, 0u64); bits!(ch[i], b, { let m = a[b] & s2; if m != 0 { let g = m.count_ones() as u64; q += g; t += g * g * g; bits!(m >> b >> 1 << b << 1, c, { let j = (0..k).find(|&j| ch[j] >> c & 1 == 1).unwrap(); if ne < 16 { e[ne] = (b, c, i, j); ne += 1; } }); } }); if q > 0 { h = h.wrapping_add(mix(q * 1000 + t)); } }
    for i in 0..ne { for j in 0..i { let (x, y) = (e[i], e[j]); let sv = (x.0 == y.0) as u64 + (x.0 == y.1) as u64 + (x.1 == y.0) as u64 + (x.1 == y.1) as u64; let sp = (x.2 == y.2) as u64 + (x.2 == y.3) as u64 + (x.3 == y.2) as u64 + (x.3 == y.3) as u64; h = h.wrapping_add(mix(77_000_000 + 10 * sp + sv)); } }
    h
}
fn banned(c: &Cfg, a: &Adj, v: usize) -> bool { let h = sig(a, v); c.ban[..c.nb].contains(&h) }
fn info(c: &Cfg, a: &Adj, w: &mut Work) -> bool {
    let n = c.n; w.free = 0; w.fresh = 0; w.base = ZV; let mut s1 = [0i32; N]; // lanes of vertices >= n must be 0
    for v in 0..n { let g = a[v].count_ones() as usize; if g > c.d { return false } w.deg[v] = g as u8; if g < c.d { w.free |= 1 << v } if g == 0 { w.fresh |= 1 << v } w.b1[v] = a[v] | 1 << v; }
    for v in 0..n { let mut b = w.b1[v]; let mut t = 0i32; bits!(a[v], u, { b |= w.b1[u]; t += w.deg[u] as i32 - 1; }); w.b2[v] = b; s1[v] = t; w.w2[v] = (1 + w.deg[v] as i32 + t) as u8; }
    if w.fresh & w.fresh.wrapping_sub(1) == 0 { w.fresh = 0 } // interchangeability is about two or more
    // several edges may have been added at once: together they must not close a forbidden short cycle
    if c.girth >= 5 { for v in 0..n { if w.w2[v] != pc(w.b2[v]) { return false } } }          // no triangle, no 4-cycle
    else if c.girth == 4 { for v in 0..n { let mut t = false; bits!(a[v], u, { if a[u] & a[v] != 0 { t = true; } }); if t { return false } } }
    w.on4 = 0;
    if c.q4 > 0 { let mut cyc = [0u64; N]; // triangle-free here; w2 - |b2| = 1 means exactly one 4-cycle through v
        for v in 0..n { let k = w.w2[v] - pc(w.b2[v]); if k == 0 { continue } if k > 1 { return false } let (mut o, mut t) = (0u64, 0u64); bits!(a[v], u, { let z = a[u] & !(1 << v); t |= o & z; o |= z; }); let z = t.trailing_zeros() as usize; cyc[v] = 1 << v | t | a[v] & a[z]; w.on4 |= 1 << v; }
        if c.q4 == 1 && w.on4.count_ones() > 4 { return false }
        if c.q4 >= 3 { let on = w.on4; let mut bad = false; bits!(on, v, { let mut z = a[v]; if c.q4 == 4 { bits!(a[v], u, { z |= a[u]; }); } if z & on & !cyc[v] != 0 { bad = true } }); if bad { return false } } }
    for v in 0..n {
        let g = w.deg[v] as i32; let mut b = w.b2[v]; let mut t = 1 + g + s1[v];
        bits!(a[v], u, { b |= w.b2[u]; t += s1[u] - (g - 1); });
        w.b3[v] = b; let r = t - b.count_ones() as i32; if r > c.f { return false }
        w.base[v] = r as u8; w.lim[v] = c.f as u8; w.lim[N + v] = 255; w.base[N + v] = 0;
    }
    w.f0 = above(&w.base, 0, c.f - 1) & c.all; w.f1 = above(&w.base, 0, c.f - 2) & c.all; w.clean = 0; for v in 0..n { if w.w2[v] == pc(w.b2[v]) { w.clean |= 1 << v } }
    if c.plim < 90 { for v in 0..n { let s2 = w.b2[v] & !w.b1[v]; let mut t = 0; bits!(s2, b, { t += (a[b] & s2).count_ones() as i32; }); if t / 2 > c.plim { return false } w.base[N + v] = (t / 2) as u8; w.lim[N + v] = c.plim as u8; }
        if c.nb > 0 { for v in 0..n { if w.base[N + v] as i32 == c.plim && banned(c, a, v) { return false } } }
        if c.q5 > 0 { let mut fu = 0u64; for v in 0..n { if w.base[N + v] as i32 == c.plim { fu |= 1 << v } } let mut zo = 0u64; bits!(fu, v, { zo |= zone(c, w, v); }); if zo & fu != 0 { return false } bits!(zo, u, { w.lim[N + u] = c.plim as u8 - 1; }); w.full = fu; } }
    true
}
// cases m1, m2, m3: may the edge xy be added without putting a vertex on two 4-cycles or two 4-cycles too close to each other?
fn pair_rule(c: &Cfg, a: &Adj, w: &Work, x: usize, y: usize) -> bool {
    let on = w.on4;
    if w.b3[x] >> y & 1 == 1 { // closes one 4-cycle x p q y for every edge pq between the neighbourhoods
        let mut k = 0; let mut z = 1u64 << x | 1 << y; bits!(a[x], p, { let m = a[p] & a[y]; if m != 0 { k += m.count_ones(); z |= 1 << p | m; } });
        if k != 1 || z & on != 0 { return false }
        if c.q4 >= 3 { let mut r = 0u64; bits!(z, v, { r |= if c.q4 == 3 { a[v] } else { w.b2[v] }; }); if r & on != 0 { return false } }
    } else if c.q4 >= 3 { let (ox, oy) = (on >> x & 1 == 1, on >> y & 1 == 1); if ox && oy { return false } if c.q4 == 4 && (ox && a[y] & on != 0 || oy && a[x] & on != 0) { return false } }
    true
}
// pentagon counts base + out: None if one is above its limit, else the vertices whose count grows to plim
#[inline(always)]
fn five(base: &Vecl, lim: &Vecl, out: &Vecl, plim: i32) -> Option<u64> { use std::arch::x86_64::*; unsafe { let mut nf = 0u64; let t = _mm256_set1_epi8(plim as i8); let zero = _mm256_setzero_si256();
    for q in 1..3 { let ld = |v: &Vecl| _mm256_load_si256((v.0.as_ptr() as *const __m256i).add(q)); let o = ld(out); let p = _mm256_add_epi8(ld(base), o);
        // block 1 holds the r-values of vertices 32..47 in its lower half: only the upper half counts here
        let hi = if q == 1 { 0xffff0000u32 } else { u32::MAX }; if _mm256_movemask_epi8(_mm256_cmpeq_epi8(_mm256_min_epu8(p, ld(lim)), p)) as u32 & hi != hi { return None }
        let m = _mm256_movemask_epi8(_mm256_andnot_si256(_mm256_cmpeq_epi8(o, zero), _mm256_cmpeq_epi8(p, t))) as u32 & hi; nf |= if q == 1 { (m >> 16) as u64 } else { (m as u64) << 16 }; }
    Some(nf) } }
// lanes 0..47 of out = bit of m1 + bit of m2, pentagon lanes = 0
#[inline(always)]
fn spread(m1: u64, m2: u64, out: &mut Vecl) { use std::arch::x86_64::*; unsafe {
    let ix = _mm256_setr_epi8(0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3); let bt = _mm256_set1_epi64x(0x8040201008040201u64 as i64);
    let f = |m: u32| { let t = _mm256_and_si256(_mm256_shuffle_epi8(_mm256_set1_epi32(m as i32), ix), bt); _mm256_cmpeq_epi8(t, bt) }; // -1 where the bit is set
    let z = _mm256_setzero_si256(); let lo = _mm256_sub_epi8(z, _mm256_add_epi8(f(m1 as u32), f(m2 as u32))); let hi = _mm256_sub_epi8(z, _mm256_add_epi8(f((m1 >> 32) as u32), f((m2 >> 32) as u32)));
    let p = out.as_mut_ptr() as *mut __m256i; _mm256_storeu_si256(p, lo); _mm256_storeu_si256(p.add(1), hi); _mm256_storeu_si256(p.add(2), z); } } // lanes 48..63 are 0 because the masks stop at vertex 47
// R1: exact effect of the single edge xy; false if a limit is broken
fn edge_inc(c: &Cfg, a: &Adj, w: &Work, x: usize, y: usize, out: &mut Vecl) -> bool {
    *out = ZV;
    if w.clean >> x & w.clean >> y & 1 == 1 && w.b3[x] >> y & 1 == 0 { // distance >= 4, unique paths of length 2 at both ends: a vertex at distance 2 from x gains one walk (to y)
        let m1 = w.b2[x] & !w.b1[x] & w.b3[y]; let m2 = w.b2[y] & !w.b1[y] & w.b3[x]; if (m1 | m2) & w.f0 | m1 & m2 & w.f1 != 0 { return false }
        let ix = w.w2[y] - pc(w.b2[y] & !w.b3[x]); let iy = w.w2[x] - pc(w.b2[x] & !w.b3[y]); if w.base[x] + ix > w.lim[x] || w.base[y] + iy > w.lim[y] { return false }
        spread(m1, m2, out); out[x] = ix; out[y] = iy;
        for (x, y) in [(x, y), (y, x)] { let k = 1 + w.deg[y]; let by = w.b1[y]; bits!(a[x], u, { let i = k - pc(by & !w.b3[u]); if w.base[u] + i > w.lim[u] { return false } out[u] = i; }); }
    } else if c.girth >= 5 { // distance >= 4: the two sides are disjoint, vertices at distance 2 from both get two separate walks
        for (x, y) in [(x, y), (y, x)] {
            let i = w.w2[y] - pc(w.b2[y] & !w.b3[x]); if w.base[x] + i > w.lim[x] { return false } out[x] = i;
        }
        for (x, y) in [(x, y), (y, x)] { let k = 1 + w.deg[y]; let by = w.b1[y];
            bits!(a[x], u, { let i = k - pc(by & !w.b3[u]); if w.base[u] + i > w.lim[u] { return false } out[u] = i;
                bits!(a[u] & !(1 << x), t, { let q = out[t] + (w.b3[t] >> y & 1) as u8; if w.base[t] + q > w.lim[t] { return false } out[t] = q; }); }); }
    } else {
        let mut cnt = [0u8; N]; let mut set = [0u64; N]; let mut aff = 0u64;
        for (x, y) in [(x, y), (y, x)] { // new walks starting on x's side and crossing to y
            cnt[x] += w.w2[y]; set[x] |= w.b2[y]; aff |= 1 << x; let k = 1 + w.deg[y]; let by = w.b1[y];
            bits!(a[x], u, { cnt[u] += k; set[u] |= by; aff |= 1 << u; bits!(a[u] & !(1 << x), t, { cnt[t] += 1; set[t] |= 1 << y; aff |= 1 << t; }); });
        }
        bits!(aff, u, { let i = cnt[u] - pc(set[u] & !w.b3[u]); if w.base[u] + i > w.lim[u] { return false } out[u] = i; });
    }
    if c.plim < 90 {
        let mid = w.b2[x] & w.b2[y]; // each vertex at distance 2 from both closes one pentagon x a m b y (girth>=5)
        if mid != 0 { if c.plim == 0 { return false }
            bits!(mid, m, { let p = w.b1[m] & a[x]; let q = w.b1[m] & a[y]; for t in [1u64 << x, 1 << y, 1 << m, p, q] { bits!(t, u, { out[N + u] += 1; }); } });
            let nf = match five(&w.base, &w.lim, out, c.plim) { None => return false, Some(z) => z };
            if c.nb > 0 && nf != 0 { let mut b = *a; b[x] |= 1 << y; b[y] |= 1 << x; let mut bad = false; bits!(nf, v, { if banned(c, &b, v) { bad = true } }); if bad { return false } }
            if c.q5 > 0 && nf != 0 { let t = nf | w.full; let mut z = 0u64; bits!(nf, v, { z |= zone(c, w, v); }); if z & t != 0 { return false } } }
        if c.q5 > 1 { let (fx, fy) = (w.full >> x & 1 == 1, w.full >> y & 1 == 1); if fx && fy || c.q5 > 2 && (fx && a[y] & w.full != 0 || fy && a[x] & w.full != 0) { return false } } // full vertices too close
    }
    true
}
// R4 for one set S = ys of new neighbours of x (every single edge already passed R1). All tests are necessary conditions.
#[inline(always)]
fn star_ok(c: &Cfg, a: &Adj, w: &Work, x: usize, ys: &[usize]) -> bool { match ys.len() { 0 | 1 => true, 2 => star_k::<2>(c, a, w, x, ys.try_into().unwrap()), 3 => star_k::<3>(c, a, w, x, ys.try_into().unwrap()), 4 => star_k::<4>(c, a, w, x, ys.try_into().unwrap()), _ => panic!("star too large") } }
fn star_k<const K: usize>(c: &Cfg, a: &Adj, w: &Work, x: usize, ys: &[usize; K]) -> bool { use std::arch::x86_64::*;
    // no forbidden short cycle through x
    for i in 1..K { let y = ys[i]; let near = match c.girth { 3 => 0, 4 => if c.q4 == 0 { w.b1[y] } else if c.q4 == 1 || (w.on4 >> x | w.on4 >> y) & 1 == 1 { w.b2[y] } else { w.b1[y] | w.b2[y] & w.on4 }, 5 => w.b2[y], _ => w.b3[y] }; for j in 0..i { if near >> ys[j] & 1 == 1 { return false } } }
    // all vertices: single-edge effects add up (limits: f for the r-values, plim or less for pentagon counts, 255 without pentagon rule)
    let ix = &w.idx[x]; let e: [&Vecl; K] = std::array::from_fn(|i| &w.inc[ix[ys[i]] as usize]);
    let ld = |v: &Vecl, i: usize| unsafe { _mm256_load_si256((v.0.as_ptr() as *const __m256i).add(i)) };
    let mut s = [ld(&w.base, 0), ld(&w.base, 1), ld(&w.base, 2)]; for v in e { for q in 0..3 { s[q] = unsafe { _mm256_add_epi8(s[q], ld(v, q)) }; } }
    let fits = |s: &[__m256i; 3]| unsafe { let g = |q: usize| _mm256_cmpeq_epi8(_mm256_min_epu8(s[q], ld(&w.lim, q)), s[q]); _mm256_movemask_epi8(_mm256_and_si256(_mm256_and_si256(g(0), g(1)), g(2))) == -1 };
    if !fits(&s) { return false }
    // x itself, exact: walks through the new neighbours against the vertices they newly cover
    let mut t = w.base[x] as i32; let mut un = 0u64; for &y in ys { t += w.w2[y] as i32; un |= w.b2[y]; }
    if c.girth == 3 { for i in 0..K { for j in 0..i { if a[ys[i]] >> ys[j] & 1 == 1 { t += 2 } } } }
    if t - (un & !w.b3[x]).count_ones() as i32 > c.f { return false }
    // each new neighbour y: walks y-x-z and y-x-z-z' (they add to r(y) unless they reach a vertex outside b3[y] and b2[x]);
    // neighbours u of y: walks u-y-x-z that end at a vertex z already within distance 3 of u (z in b3[u] = u in b3[z])
    let room = |k: i32| unsafe { let t = _mm256_set1_epi8((c.f - k) as i8); _mm256_movemask_epi8(_mm256_cmpgt_epi8(s[0], t)) as u32 as u64 | (_mm256_movemask_epi8(_mm256_cmpgt_epi8(s[1], t)) as u32 as u64 & 0xffff) << 32 }; // vertices with s > f - k
    let t1 = room(1); let t2 = if K > 2 { room(2) } else { 0 }; let t3 = if K > 3 { room(3) } else { 0 }; let b2x = w.b2[x];
    for i in 0..K { let y = ys[i]; let mut t = w.base[y] + e[i][y]; let q = w.b3[y] | b2x; let ay = a[y]; let (mut m1, mut m2, mut m3) = (0u64, 0u64, 0u64);
        for j in 0..K { if j != i { let z = ys[j]; t += pc(w.b1[z] & q); let m = ay & w.b3[z]; m3 |= m2 & m; m2 |= m1 & m; m1 |= m; } }
        if t as i32 > c.f || m1 & t1 | m2 & t2 | m3 & t3 != 0 { return false } }
    // pentagons x y g h z
    if c.plim < 90 && c.plim > 0 { let mut any = false; let mut p = ZV;
        for i in 1..K { for j in 0..i { let (y, z) = (ys[i], ys[j]); if w.b3[y] >> z & 1 == 1 { any = true; bits!(a[y], g, { bits!(a[g] & a[z], h, { for u in [x, y, g, h, z] { p[N + u] += 1; } }); }); } } }
        if any { for q in 1..3 { s[q] = unsafe { _mm256_add_epi8(s[q], ld(&p, q)) }; } if !fits(&s) { return false } } }
    true
}
// search for admissible completions of x: at most `left` star tests, untouched vertices only in order, every demand met
struct Srch<'a> { c: &'a Cfg, a: &'a Adj, w: &'a Work, bad: &'a mut Adj, x: usize, m: usize, fr: u64, left: i64, cap: usize, res: Vec<u64>, one: u64, over: bool }
fn rec(s: &mut Srch, ys: &mut [usize; 4], h: usize, st: u64, allow: u64, un: u16) -> bool { // true = stop; un = demands not met yet
    if h == s.m { if s.cap == 1 { s.one = st; return true } if s.res.len() == s.cap { s.over = true; return true } s.res.push(st); return false }
    let mut base = allow;
    if un != 0 { let mut bc = u32::MAX; let mut inter = allow; let l = &s.w.dem[s.x]; let mut u = un;
        while u != 0 { let z = l[u.trailing_zeros() as usize] & allow; u &= u - 1; let k = z.count_ones(); if k == 0 { return false } inter &= z; if k < bc { bc = k; base = z } }
        if s.m - h == 1 { base = inter } }
    let mut al = allow;
    while base != 0 { let y = base.trailing_zeros() as usize; base &= base - 1; al &= !(1 << y); // a set is reached once: through its lowest member in the chosen demand
        if s.fr >> y & 1 == 1 && s.fr & ((1u64 << y) - 1) & !st != 0 { continue }
        ys[h] = y;
        if h > 0 { if s.bad[y] & st != 0 { continue } s.left -= 1; if s.left < 0 { s.over = true; return true }
            if !star_ok(s.c, s.a, s.w, s.x, &ys[..h + 1]) { if h == 1 { let z = ys[0]; if s.fr >> y & 1 == 0 && s.fr >> z & 1 == 0 { s.bad[z] |= 1 << y; s.bad[y] |= 1 << z; } } continue } }
        if rec(s, ys, h + 1, st | 1 << y, al, un & !s.w.dm[s.x][y]) { return true } }
    false
}
// some admissible completion of x that contains `must` (N = no demand) and avoids `avoid` (N = none). None = there is none; Some(0) = gave up
fn find_star(c: &Cfg, a: &Adj, w: &Work, bad: &mut Adj, cand: u64, x: usize, must: usize, avoid: usize) -> Option<u64> {
    let m = c.d - w.deg[x] as usize; let mut s = Srch { c, a, w, bad, x, m, fr: cand & w.fresh, left: 400, cap: 1, res: Vec::new(), one: 0, over: false };
    let mut ys = [0usize; 4]; let mut al = cand; if avoid < N { al &= !(1 << avoid) } let un = ((1u32 << w.nd[x]) - 1) as u16;
    if must < N { ys[0] = must; rec(&mut s, &mut ys, 1, 1 << must, al & !(1 << must), un & !w.dm[x][must]); } else { rec(&mut s, &mut ys, 0, 0, al, un); }
    if s.one != 0 { Some(s.one) } else if s.over { Some(0) } else { None }
}
// all admissible completions of x; false if there are more than cap (or the search was cut short: more than lim star tests)
fn enumerate(c: &Cfg, a: &Adj, w: &Work, cand: u64, x: usize, cap: usize, lim: i64, res: &mut Vec<u64>) -> bool { let mut bad = w.bad[x]; let bad = &mut bad;
    let m = c.d - w.deg[x] as usize; let mut s = Srch { c, a, w, bad, x, m, fr: cand & w.fresh, left: lim, cap: cap.max(2), res: std::mem::take(res), one: 0, over: false }; s.res.clear();
    let mut ys = [0usize; 4]; rec(&mut s, &mut ys, 0, 0, cand, ((1u32 << w.nd[x]) - 1) as u16); *res = std::mem::take(&mut s.res); !s.over
}
#[derive(PartialEq)]
enum Res { Dead, Done, Open }
// R3, R6 and R7: demands of every vertex; pushes forced edges, false = dead. Returns in `ch` the vertices whose list changed.
#[inline(always)]
fn put_dem(l: &mut [u64; MD], k: &mut usize, t: u64, fr: u64) { // keep only minimal sets; if full keep the smaller ones
    let t = if t & fr != 0 { t | fr } else { t }; // fr = the untouched candidates here: a demand must treat them alike (a larger set is a weaker demand)
    let mut i = 0; while i < *k { if l[i] & !t == 0 { return } if t & !l[i] == 0 { *k -= 1; l[i] = l[*k]; } else { i += 1 } }
    if *k < MD { l[*k] = t; *k += 1; } else { let j = (0..MD).max_by_key(|&j| l[j].count_ones()).unwrap(); if t.count_ones() < l[j].count_ones() { l[j] = t; } }
}
fn demands(c: &Cfg, a: &Adj, w: &mut Work, cand: &Adj, force: &mut Vec<(usize, usize)>, ch: &mut u64) -> bool {
    let n = c.n; let mut p1 = [0u64; N]; let mut q2 = [0u64; N]; *ch = 0;
    for v in 0..n { p1[v] = a[v] | cand[v]; }
    let mut one = [0u64; N]; let mut two = [0u64; N]; // reached through one / at least two different middle vertices
    for v in 0..n { let (mut o, mut t) = (0u64, 0u64); bits!(p1[v], u, { t |= o & p1[u]; o |= p1[u]; }); one[v] = o; two[v] = t; q2[v] = o | p1[v] | 1 << v; }
    let mut l = [[0u64; MD]; N]; let mut nk = [0usize; N];
    for x in 0..n { // q2 is symmetric, so the u that a present neighbour (or two, or a candidate) of x can serve are unions of q2-sets
        let un = c.all & !w.b3[x]; if un == 0 { continue }
        let (mut e1, mut e2, mut t1) = (0u64, 0u64, 0u64); bits!(a[x], s, { e2 |= e1 & q2[s]; e1 |= q2[s]; }); bits!(cand[x], y, { t1 |= q2[y]; });
        let own = un & cand[x]; let rel = own | un & !e1 | un & e1 & !e2 & !t1;
        bits!(rel, u, {
            let q = if own >> u & 1 == 1 { p1[u] | 1 << u | two[u] | one[u] & !p1[x] } else { q2[u] }; // the path from x to u does not pass through x again
            let e = a[x] & q; let t = cand[x] & q;
            if e == 0 { if t == 0 { return false } if t & (t - 1) == 0 { force.push((x, t.trailing_zeros() as usize)); } put_dem(&mut l[x], &mut nk[x], t, cand[x] & w.fresh); }
            else if t == 0 && e & (e - 1) == 0 { // R7 (here u is not a candidate of x, so x is not in p1[u])
                let s = e.trailing_zeros() as usize; let ps = a[s] & p1[u]; let ns = cand[s] & (p1[u] | 1 << u);
                if ps == 0 { if ns == 0 { return false } if ns & (ns - 1) == 0 { force.push((s, ns.trailing_zeros() as usize)); } put_dem(&mut l[s], &mut nk[s], ns, cand[s] & w.fresh); }
                else if ns == 0 && ps & (ps - 1) == 0 { force.push((ps.trailing_zeros() as usize, u)); }
            }
        });
    }
    for x in 0..n { let k = nk[x]; l[x][..k].sort_unstable(); if k != w.nd[x] || l[x][..k] != w.dem[x][..k] { *ch |= 1 << x; w.dem[x] = l[x]; w.nd[x] = k; let q = &mut w.dm[x]; *q = [0; N]; for i in 0..k { bits!(l[x][i], y, { q[y] |= 1 << i; }); } } }
    true
}
fn propagate(c: &Cfg, a: &mut Adj, cand: &mut Adj, w: &mut Work) -> Res {
    let n = c.n;
    loop {
        w.nodes += 1;
        if !info(c, a, w) { return Res::Dead }
        if w.free == 0 { return if (0..n).all(|v| w.b3[v] == c.all) { Res::Done } else { Res::Dead } }
        for x in 0..n { if w.free >> x & 1 == 0 { cand[x] = 0 } else { cand[x] &= w.free & !(match c.girth { 3 => w.b1[x], 4 if c.q4 != 1 => w.b2[x], _ => w.b3[x] }) } }
        // R1
        let mut inc = std::mem::take(&mut w.inc); let mut ne = 0;
        // vertices with the least room first, so that a dead state is seen early
        let mut ord = [(0u8, 0u8); N]; let mut no = 0; bits!(w.free, x, { ord[no] = (pc(cand[x]) + w.deg[x], x as u8); no += 1; }); ord[..no].sort_unstable(); let mut done = 0u64; let mut dead = false;
        for &(_, x) in &ord[..no] { let x = x as usize;
            bits!(cand[x] & !done, y, {
                if cand[y] >> x & 1 == 0 { cand[x] &= !(1 << y); continue }
                if inc.len() == ne { inc.push(ZV) } if (c.q4 < 2 || pair_rule(c, a, w, x, y)) && edge_inc(c, a, w, x, y, &mut inc[ne]) { w.idx[x][y] = ne as u16; w.idx[y][x] = ne as u16; ne += 1; } else { cand[x] &= !(1 << y); cand[y] &= !(1 << x); } });
            done |= 1 << x; if (pc(cand[x]) as usize) < c.d - w.deg[x] as usize { dead = true; break } }
        w.inc = inc; if dead { return Res::Dead }
        let mut force: Vec<(usize, usize)> = vec![];
        // R2
        bits!(w.free, x, { let m = c.d as u32 - w.deg[x] as u32; let k = cand[x].count_ones(); if k < m { dead = true; } else if k == m { bits!(cand[x], y, { force.push((x, y)); }); } });
        let mut ch = 0u64; if dead || !demands(c, a, w, cand, &mut force, &mut ch) { return Res::Dead }
        if force.is_empty() {
            w.sure = [0; N]; // sure[x] >> y: sup[x][y] passed star_ok for exactly this graph
            // R4 + R6. Of two or more untouched vertices only the lowest is examined; what holds for it holds for all of them.
            let mut bad = std::mem::take(&mut w.bad); let fr = w.fresh; let low = fr & fr.wrapping_neg(); let all = w.free & !fr | low; let mut dirty = all; let mut cut = false;
            loop {
                while dirty != 0 { for &(_, x) in &ord[..no] { let x = x as usize; if dirty >> x & 1 == 0 { continue } dirty &= !(1 << x); let m = c.d as u32 - w.deg[x] as u32; let xs = if fr >> x & 1 == 1 { fr } else { 1 << x };
                    let rep = { let f = cand[x] & fr; f & f.wrapping_neg() }; let mut rem = 0u64; let mut inter = !0u64;
                    if m == 1 { for i in 0..w.nd[x] { rem |= cand[x] & !w.dem[x][i]; } inter = 0; }
                    else { let mut cov = 0u64; bits!(cand[x] & !fr | rep, y, {
                        if cov >> y & 1 == 1 { continue } // member of a completion already found good
                        let mut t = 0u64;
                        for i in 0..2 { let z: u64 = if i == 0 { w.sup[x][y] } else { w.psup[x][y] }; if z >> y & 1 == 1 && z.count_ones() == m && z & !cand[x] == 0 && { let mut o = 0u16; bits!(z, q, { o |= w.dm[x][q]; }); o as u32 == (1u32 << w.nd[x]) - 1 } { if i == 0 && w.sure[x] >> y & 1 == 1 { t = z; break }
                            let mut ys = [0usize; 4]; let mut k = 0; let mut no = false; bits!(z, q, { ys[k] = q; k += 1; if bad[x][q] & z != 0 { no = true } }); if !no && star_ok(c, a, w, x, &ys[..k]) { t = z; break } } }
                        if t == 0 { let r = find_star(c, a, w, &mut bad[x], cand[x] & !rem, x, y, N); match r { None => { rem |= if 1 << y == rep { cand[x] & fr } else { 1 << y }; continue } Some(0) => continue, Some(z) => { t = z; } } }
                        bits!(t, z, { w.sup[x][z] = t; }); w.sure[x] |= t; cov |= t; inter &= t;
                    }); }
                    if rem != 0 { cut = true; bits!(xs, z, { cand[z] &= !rem; }); bits!(rem, y, { cand[y] &= !xs; }); dirty |= rem & !fr | (if m > 1 { 1 << x } else { 0 }) | (if (rem | xs) & fr != 0 { low } else { 0 }); if cand[x].count_ones() < m { w.bad = bad; return Res::Dead } continue }
                    // an edge in every remembered completion may be forced: look for a completion without it
                    if inter != !0 { bits!(inter & !fr, y, { if inter >> y & 1 == 1 { let r = find_star(c, a, w, &mut bad[x], cand[x], x, N, y); match r { None => { bits!(xs, z, { force.push((z, y)); }); } Some(0) => {} Some(t) => inter &= t } } }); }
                } }
                if !cut { break } cut = false;
                let mut dead = false; bits!(w.free, x, { if cand[x].count_ones() < c.d as u32 - w.deg[x] as u32 { dead = true } });
                if dead || !demands(c, a, w, cand, &mut force, &mut ch) { w.bad = bad; return Res::Dead }
                if !force.is_empty() { break } dirty = ch & all;
            }
            w.bad = bad; if force.is_empty() { return Res::Open }
        }
        for (x, y) in force { a[x] |= 1 << y; a[y] |= 1 << x; cand[x] &= !(1 << y); cand[y] &= !(1 << x); }
    }
}
fn full_cand(c: &Cfg, a: &Adj) -> Adj { let mut s = [0; N]; for v in 0..c.n { s[v] = c.all & !(1 << v) & !a[v] } s }
fn put(a: &mut Adj, x: usize, s: u64) { a[x] |= s; bits!(s, y, { a[y] |= 1 << x; }); }

static LOOK: AtomicUsize = AtomicUsize::new(6);
static WT: AtomicUsize = AtomicUsize::new(0); // weight (per 1000) of each edge gained when the new children of a vertex are added up
const CAP: usize = 64;
type Hash = (u64, u64);
// all children of a state (complete graphs included), with their labels. known(edges, label) = this class is already stored
fn expand(c: &Cfg, a0: &Adj, w: &mut Work, known: &dyn Fn(usize, Hash) -> bool, out: &mut Vec<(Adj, Hash)>) {
    for t in w.bad.iter_mut() { *t = [0; N] }
    let n = c.n; let mut a = *a0; let mut cand = full_cand(c, &a); let kk = LOOK.load(Ordering::Relaxed).max(1); let wt = WT.load(Ordering::Relaxed) as f64 / 1000.0;
    loop {
        match propagate(c, &mut a, &mut cand, w) { Res::Dead => return, Res::Done => { out.push((a, canon(n, &a))); return } Res::Open => {} }
        // w describes `a` now; list the completions of every vertex, up to a cap
        { let Work { sup, psup, bad, pbad, .. } = &mut *w; psup.copy_from_slice(sup); pbad.copy_from_slice(bad); }
        let mut l: Vec<(usize, u8, usize, Vec<u64>)> = vec![]; let mut cap = CAP; let fre = w.free;
        let mut xs = [(0u64, 0u8); N]; let mut nx = 0; bits!(w.free & !w.fresh | (w.fresh & w.fresh.wrapping_neg()), x, { let k = pc(cand[x]) as u64; xs[nx] = (match c.d as u8 - w.deg[x] { 1 => k, 2 => k * k / 2, 3 => k * k * k / 6, _ => k * k * k * k / 24 }, x as u8); nx += 1; }); xs[..nx].sort_unstable();
        loop { for &(_, x) in &xs[..nx] { let x = x as usize; let cc = if l.len() < kk { cap } else { cap.min(l[kk - 1].0) }; let mut r = vec![]; // a vertex with more than cc completions is not among the best kk
                if enumerate(c, &a, w, cand[x], x, cc, (cap.min(1 << 50) as i64).saturating_mul(200), &mut r) { if r.is_empty() { return } let t = (r.len(), w.deg[x], x, r); let i = l.partition_point(|q| (q.0, q.1, q.2) < (t.0, t.1, t.2)); l.insert(i, t); l.truncate(kk); } }
            if !l.is_empty() { break } cap *= 8; if cap > 1 << 40 { panic!("open state without an expandable vertex") } } // cannot be skipped silently
        let e0 = edges(n, &a) as f64;
        let mut best: Option<(f64, Vec<(Adj, Hash)>)> = None; let mut one: Option<(Adj, Adj)> = None;
        for (_, _, x, st) in l { let mut k = 0; let mut first = None; let mut u: Vec<(Adj, Hash)> = vec![]; let mut sc = 0.0; let lim = best.as_ref().map_or(f64::MAX, |b| b.0); let mut cut = false;
            for s in st { bits!(fre, v, { w.bad[v] = w.pbad[v]; }); let mut b = a; let mut cb = cand; put(&mut b, x, s); cb[x] = 0; for v in 0..n { cb[v] &= !(1 << x) }
                if propagate(c, &mut b, &mut cb, w) == Res::Dead { continue }
                k += 1; let h = canon(n, &b); if k == 1 { first = Some((b, cb)); } if u.iter().any(|q| q.1 == h) { continue } let e = edges(n, &b); if !known(e, h) { sc += (-(e as f64 - e0) * wt).exp(); } u.push((b, h)); if sc >= lim { cut = true; break } }
            if cut { continue } if k == 0 { return } if k == 1 { one = first; break }
            if sc < lim { let z = sc == 0.0; best = Some((sc, u)); if z { break } } }
        if let Some((b, cb)) = one { a = b; cand = cb; { let Work { bad, pbad, .. } = &mut *w; bad.copy_from_slice(pbad); } if (0..n).all(|v| a[v].count_ones() as usize == c.d) { out.push((a, canon(n, &a))); return } continue }
        out.append(&mut best.unwrap().1); return;
    }
}

// ---------- labelling: merging only when an explicit relabelling gives the same matrix (128-bit hash) ----------
#[inline(always)]
fn mix(mut z: u64) -> u64 { z = z.wrapping_add(0x9E3779B97F4A7C15); z = (z ^ (z >> 30)).wrapping_mul(0xBF58476D1CE4E5B9); z = (z ^ (z >> 27)).wrapping_mul(0x94D049BB133111EB); z ^ (z >> 31) }
fn refine(n: usize, a: &Adj, col: &mut Adj) -> usize {
    let mut k = 0;
    loop {
        let mut nc = [0u64; N];
        for v in 0..n { let mut t = 0u64; bits!(a[v], u, { t = t.wrapping_add(mix(col[u] ^ 0x51ED270B)); }); nc[v] = mix(col[v].wrapping_mul(3).wrapping_add(mix(t))); }
        let mut q = nc; q[..n].sort_unstable(); let mut m = 1; for i in 1..n { if q[i] != q[i - 1] { m += 1 } }
        *col = nc; if m == k { return k } k = m; if k == n { return k }
    }
}
fn cert(n: usize, a: &Adj, col: &Adj) -> (u64, u64) {
    let mut ord: Vec<usize> = (0..n).collect(); ord.sort_by_key(|&v| col[v]); let mut pos = [0usize; N]; for (i, &v) in ord.iter().enumerate() { pos[v] = i }
    let (mut h1, mut h2) = (0x1234567u64, 0xABCDEF89u64);
    for &v in &ord { let mut m = 0u64; bits!(a[v], u, { m |= 1 << pos[u]; }); h1 = mix(h1 ^ m); h2 = mix(h2.rotate_left(17).wrapping_mul(0xD6E8FEB86659FD93) ^ m.wrapping_mul(0xA0761D6478BD642F)); }
    (h1, h2)
}
fn canon_rec(n: usize, a: &Adj, col: Adj, k: usize, best: &mut Option<(u64, u64)>, left: &mut i32) {
    if *left <= 0 { return }
    if k == n { *left -= 1; let c = cert(n, a, &col); if best.map_or(true, |b| c < b) { *best = Some(c) } return }
    let mut cnt: HashMap<u64, u32> = HashMap::with_capacity(n); for v in 0..n { *cnt.entry(col[v]).or_insert(0) += 1 }
    let (_, tc) = cnt.iter().filter(|(_, &m)| m > 1).map(|(&h, &m)| (m, h)).min().unwrap();
    let mut seen: Vec<u64> = vec![]; let mut br: Vec<(u64, Adj, usize)> = vec![];
    for v in 0..n { if col[v] == tc && !seen.contains(&a[v]) { seen.push(a[v]); let mut c2 = col; c2[v] = mix(c2[v] ^ 0xDEADBEEF); let k2 = refine(n, a, &mut c2);
        let mut q: Vec<u64> = c2[..n].to_vec(); q.sort_unstable(); let mut h = 0; for x in q { h = mix(h ^ x) } br.push((h, c2, k2)); } }
    let mn = br.iter().map(|b| b.0).min().unwrap();
    for (h, c2, k2) in br { if h == mn { canon_rec(n, a, c2, k2, best, left) } }
}
// vertices with the same neighbours can be exchanged freely, so numbering them within their class loses nothing and saves branching
fn canon_mark(n: usize, a: &Adj, u: usize) -> (u64, u64) { let mut col = [7u64; N]; col[u] = 11; let k = refine(n, a, &mut col); let mut b = None; let mut left = 48; canon_rec(n, a, col, k, &mut b, &mut left); b.unwrap() }
fn canon(n: usize, a: &Adj) -> (u64, u64) { let mut col = [0u64; N]; for v in 0..n { let mut r = 7u64; for u in 0..v { r += (a[u] == a[v]) as u64; } col[v] = mix(r); } let k = refine(n, a, &mut col); let mut b = None; let mut left = 48; canon_rec(n, a, col, k, &mut b, &mut left); b.unwrap() }

// a state with e edges takes e + (n+1)/2 bytes: for each v the number of larger neighbours (4 bits), then those neighbours
fn size(n: usize, e: usize) -> usize { e + (n + 1) / 2 }
fn pack(n: usize, a: &Adj, out: &mut Vec<u8>) { let h = (n + 1) / 2; let s = out.len(); out.resize(s + h, 0); for v in 0..n { let up = a[v] >> v >> 1 << v << 1; out[s + v / 2] |= (up.count_ones() as u8) << (4 * (v & 1)); bits!(up, u, { out.push(u as u8); }); } }
fn unpack(n: usize, p: &[u8]) -> Adj { let mut a = [0u64; N]; let mut i = (n + 1) / 2; for v in 0..n { for _ in 0..p[v / 2] >> (4 * (v & 1)) & 15 { let u = p[i] as usize; i += 1; a[v] |= 1 << u; a[u] |= 1 << v; } } assert!(i == p.len()); a }
fn edges(n: usize, a: &Adj) -> usize { (0..n).map(|v| a[v].count_ones() as usize).sum::<usize>() / 2 }
fn from(e: &[(usize, usize)]) -> Adj { let mut a = [0; N]; for &(x, y) in e { a[x] |= 1 << y; a[y] |= 1 << x } a }

fn config(n: usize, d: usize, case: &str) -> Cfg {
    let dd = d as i32; let f = dd * dd * dd - dd * dd + dd + 1 - n as i32; assert!(n <= N && n > d + 1 && (3..=4).contains(&d) && f >= 0);
    let (plim, girth) = match case { "any5" => (99, 5), "any4" | "c4" | "c4s" | "m0" | "m1" | "m2" | "m3" => (99, 4), "any3" | "c3" => (99, 3), "p0" => (0, 6), p if p.starts_with('p') => (pnum(p).parse().unwrap(), 5), _ => panic!("case") };
    Cfg { n, d, f, plim, girth, all: (1u64 << n) - 1, q4: match case { "c4s" => 1, "m1" => 2, "m2" => 3, "m3" => 4, _ => 0 }, q5: if case.starts_with('p') && plim > 0 { match &case[1 + pnum(case).len()..] { "" | "d1" | "t" => 0, "s" => 1, "d2" => 2, "d3" => 3, _ => panic!("case") } } else { 0 }, nb: 0, ban: [0; 64] }
}
fn pnum(p: &str) -> &str { let k = p[1..].bytes().take_while(|b| b.is_ascii_digit()).count(); &p[1..1 + k] }
fn start_states(c: &Cfg, case: &str) -> Vec<Adj> {
    let d = c.d; let mut w = Work::new();
    if case.starts_with("any") { return vec![from(&(1..=d).map(|i| (0, i)).collect::<Vec<_>>())] }
    if case == "c4" || case == "c4s" { let mut e = vec![(0, 1), (1, 2), (2, 3), (3, 0)]; for i in 0..d - 2 { e.push((0, 4 + i)) } return vec![from(&e)] }
    if case.starts_with('m') { let sq = |o: usize| vec![(o, o + 1), (o + 1, o + 2), (o + 2, o + 3), (o + 3, o)]; let mut v = vec![];
        match case { "m0" => { let star: Vec<(usize, usize)> = (1..=d).map(|i| (0, i)).collect(); let q = d + 1; // root 0 with neighbours 1..d
                let mut l = vec![vec![(1, q), (2, q), (2, q + 1), (3, q + 1)], vec![(1, q), (2, q), (3, q)]]; if d == 4 { l.push(vec![(1, q), (2, q), (3, q + 1), (4, q + 1)]) } // two 4-cycles at 0: sharing an edge / the opposite vertex / only 0
                for x in l { let mut e = star.clone(); e.extend(x); if e.iter().all(|p| p.0.max(p.1) < c.n) { v.push(from(&e)) } } }
            _ => { let mut e = sq(0); e.extend(sq(4)); e.extend(match case { "m1" => vec![(0, 4)], "m2" => vec![(0, 8), (8, 4)], _ => vec![(0, 8), (8, 9), (9, 4)] }); if e.iter().all(|p| p.0.max(p.1) < c.n) { v.push(from(&e)) } } }
        return v }
    if case == "c3" { let mut e = vec![(0, 1), (1, 2), (2, 0)]; for i in 0..d - 2 { e.push((0, 3 + i)) } return vec![from(&e)] }
    let k: usize = c.plim as usize; let q = d - 1; let mut e: Vec<(usize, usize)> = (1..=d).map(|i| (0, i)).collect(); for i in 0..d { for j in 0..q { e.push((1 + i, 1 + d + i * q + j)) } }
    if 1 + d + d * q > c.n { return vec![] }
    let mut cur = vec![from(&e)]; // add the k edges inside the second level one at a time, up to isomorphism; no pentagon limit is used here
    let cc = Cfg { plim: 99, ..*c };
    for _ in 0..k { let mut nx = vec![]; let mut seen = HashSet::new(); for a in &cur { assert!(info(&cc, a, &mut w)); for x in 1 + d..1 + d + d * q { for y in x + 1..1 + d + d * q {
        if w.b3[x] >> y & 1 == 1 || w.deg[x] as usize >= d || w.deg[y] as usize >= d { continue } let mut b = *a; put(&mut b, x, 1 << y); let mut w2 = Work::new(); if info(c, &b, &mut w2) && seen.insert(canon_mark(c.n, &b, 0)) { nx.push(b) } } } } cur = nx }
    // d1, d2, d3: a second full vertex u at that distance from the root 0, whose second neighbourhood is complete
    let dist = match case[1 + pnum(case).len()..].as_bytes() { [b'd', t] => t - b'0', _ => return cur }; let mut st: Vec<(Adj, usize)> = vec![];
    for a in &cur { assert!(info(&cc, a, &mut w)); let two = w.b2[0] & !w.b1[0]; let new = (!a.iter().take(c.n).enumerate().fold(0u64, |m, (v, r)| if *r != 0 { m | 1 << v } else { m })).trailing_zeros() as usize;
        match dist { 1 => bits!(a[0], u, { st.push((*a, u)); }), 2 => bits!(two, u, { st.push((*a, u)); }), _ => if new < c.n { bits!(two, z, { if (w.deg[z] as usize) < d { let mut b = *a; put(&mut b, new, 1 << z); st.push((b, new)); } }); } } }
    fill_pentagons(c, st)
}
// every graph of the case that contains one of the marked states (a, u), with u on exactly plim pentagons, contains one of the results with the
// same mark: pentagons through u are added one at a time in all ways (untouched vertices in order), up to isomorphism fixing u
fn fill_pentagons(c: &Cfg, mut cur: Vec<(Adj, usize)>) -> Vec<Adj> {
    let mut w = Work::new(); let mut done: HashSet<Hash> = HashSet::new(); let mut res = vec![]; let mut seen: HashSet<Hash> = HashSet::new();
    while !cur.is_empty() { let mut nx: Vec<(Adj, usize)> = vec![];
        for (a, u) in &cur { let u = *u; if !info(c, a, &mut w) { continue } if w.base[N + u] as i32 == c.plim { if done.insert(canon(c.n, a)) { res.push(*a) } continue }
            let b3 = w.b3; let old = w.base[N + u]; let mut l: Vec<Adj> = vec![]; paths(c, &b3, *a, u, u, 1 << u, 0, &mut l);
            for b in l { if b != *a && info(c, &b, &mut w) && w.base[N + u] > old && seen.insert(canon_mark(c.n, &b, u)) { nx.push((b, u)) } } }
        cur = nx }
    res
}
// all ways to complete a closed walk u-x-y-z-t-u of five different vertices; b3 = distance <= 3 before (a new edge there would close a short cycle)
fn paths(c: &Cfg, b3: &Adj, b: Adj, u: usize, v: usize, used: u64, h: usize, out: &mut Vec<Adj>) {
    let free = |x: usize| (b[x].count_ones() as usize) < c.d;
    if h == 4 { if b[v] >> u & 1 == 1 { out.push(b) } else if free(v) && free(u) && b3[v] >> u & 1 == 0 { let mut q = b; put(&mut q, v, 1 << u); out.push(q) } return }
    let mut un = 0u64; for x in 0..c.n { if b[x] == 0 { un |= 1 << x } } let mut m = b[v]; if free(v) { for x in 0..c.n { if free(x) && b3[v] >> x & 1 == 0 && (un >> x & 1 == 0 || un & ((1u64 << x) - 1) == 0) { m |= 1 << x } } }
    bits!(m & !used, x, { let mut q = b; if b[v] >> x & 1 == 0 { put(&mut q, v, 1 << x) } paths(c, b3, q, u, x, used | 1 << x, h + 1, out); });
}
// the runs of a typed case: (configuration with its forbidden types, start states, position in the order)
fn typed(c: &Cfg, start: Vec<Adj>) -> Vec<(Cfg, Vec<Adj>, usize)> {
    let mut ts: Vec<(u64, Vec<Adj>)> = vec![]; for a in start { let h = sig(&a, 0); if let Some(t) = ts.iter_mut().find(|t| t.0 == h) { t.1.push(a) } else { ts.push((h, vec![a])) } }
    let ord: Vec<usize> = std::env::var("ORDER").map_or((0..ts.len()).collect(), |x| x.split(',').map(|i| i.parse().unwrap()).collect()); let mut z = ord.clone(); z.sort_unstable(); assert!(z == (0..ts.len()).collect::<Vec<_>>(), "ORDER must list every type 0..{} once", ts.len());
    let mut r = vec![]; let mut cc = *c; for (i, &t) in ord.iter().enumerate() { r.push((cc, ts[t].1.clone(), t)); if i + 1 < ord.len() { cc.ban[cc.nb] = ts[t].0; cc.nb += 1; } }
    println!("typed runs: {} types from {} start states, order {:?}, start states per type {:?}", ts.len(), ts.iter().map(|t| t.1.len()).sum::<usize>(), ord, ts.iter().map(|t| t.1.len()).collect::<Vec<_>>()); r
}
fn main() {
    let v: Vec<String> = std::env::args().collect(); let n: usize = v[1].parse().unwrap(); let d: usize = v[2].parse().unwrap(); let case = v[3].as_str(); let th: usize = v[4].parse().unwrap();
    let maxst: usize = v.get(5).map_or(12_000_000, |x| x.parse().unwrap());
    if let Ok(l) = std::env::var("WT") { WT.store(l.parse().unwrap(), Ordering::Relaxed) }
    if let Ok(l) = std::env::var("LOOK") { LOOK.store(l.parse().unwrap(), Ordering::Relaxed) }
    let c = config(n, d, case); let t0 = Instant::now(); let mut start = start_states(&c, case); let ns = start.len(); let pt = std::env::var("PART").unwrap_or("0/1".into()); let (pi, pm) = pt.split_once('/').map(|(a, b)| (a.parse::<usize>().unwrap(), b.parse::<usize>().unwrap())).unwrap(); assert!(pi < pm);
    if case.starts_with('p') && case.ends_with('t') { assert!(pm == 1); let runs = typed(&c, start); let (lo, hi) = std::env::var("TYPES").map_or((0, runs.len() - 1), |x| { let (a, b) = x.split_once('-').unwrap(); (a.parse().unwrap(), b.parse().unwrap()) }); let mut tot = [0u64; 4]; let mut full = true;
        println!("n={} d={} f={} case={} LOOK={} positions {}-{} of 0-{}", n, d, c.f, case, LOOK.load(Ordering::Relaxed), lo, hi, runs.len() - 1);
        for (i, (cc, st, t)) in runs.iter().enumerate() { if i < lo || i > hi { full = false; continue } let r = run(cc, &format!("{}[{}:type{}]", case, i, t), &pt, st, th, maxst); for q in 0..4 { tot[q] = if q == 3 { tot[q].max(r[q]) } else { tot[q] + r[q] } } }
        println!("RESULT n={} d={} case={} {} positions {}-{} of 0-{} LOOK={} classes {} nodes {} peak waiting {} graphs {} (counted once per type run) time {:.1}s", n, d, case, if full { "COMPLETE" } else { "PARTIAL" }, lo, hi, runs.len() - 1, LOOK.load(Ordering::Relaxed), tot[0], tot[1], tot[3], tot[2], t0.elapsed().as_secs_f64()); return }
    let mut ns = ns; let mut src = String::new();
    if let Ok(p) = std::env::var("FROM") { let (l, h) = load(&p, n, d, case); start = l; ns = start.len(); src = format!(" from {} check sum {:016x}", p, h); }
    let mut i = 0; start.retain(|_| { i += 1; (i - 1) % pm == pi });
    println!("n={} d={} f={} case={} start states {}{} LOOK={} PART={} uses {} of them ({:.1}s)", n, d, c.f, case, ns, src, LOOK.load(Ordering::Relaxed), pt, start.len(), t0.elapsed().as_secs_f64());
    run(&c, case, &pt, &start, th, maxst);
}
// file of waiting states: one text line "n d case count checksum", then for each state one byte with its number of edges and its packed form
fn sum64(b: &[u8]) -> u64 { let mut h = 0x9E3779B97F4A7C15u64; for q in b.chunks(8) { let mut x = 0u64; for &y in q { x = x << 8 | y as u64 } h = mix(h ^ x) } h }
fn save(p: &str, n: usize, d: usize, case: &str, st: &[Adj]) -> u64 { let mut b: Vec<u8> = vec![]; for a in st { b.push(edges(n, a) as u8); pack(n, a, &mut b); } let h = sum64(&b); let mut o = format!("{} {} {} {} {:016x}\n", n, d, case, st.len(), h).into_bytes(); o.extend(b); std::fs::write(p, o).unwrap(); h }
fn load(p: &str, n: usize, d: usize, case: &str) -> (Vec<Adj>, u64) { let b = std::fs::read(p).unwrap(); let i = b.iter().position(|&x| x == b'\n').unwrap(); let t = String::from_utf8(b[..i].to_vec()).unwrap(); let t: Vec<&str> = t.split(' ').collect(); assert!(t[0] == n.to_string() && t[1] == d.to_string() && t[2] == case, "file is for another case");
    let b = &b[i + 1..]; let h = sum64(b); assert!(format!("{:016x}", h) == t[4], "check sum"); let mut st = vec![]; let mut i = 0; while i < b.len() { let z = size(n, b[i] as usize); st.push(unpack(n, &b[i + 1..i + 1 + z])); assert!(edges(n, &st[st.len() - 1]) == b[i] as usize); i += 1 + z } assert!(st.len().to_string() == t[3]); (st, h) }
// the complete search from the given start states; returns classes, nodes, graphs, peak
fn run(c: &Cfg, case: &str, pt: &str, start: &[Adj], th: usize, maxst: usize) -> [u64; 4] {
    let (n, d) = (c.n, c.d); let t0 = Instant::now();
    let top = n * d / 2; type Bin = Mutex<(HashSet<(u64, u64)>, Vec<u8>)>;
    let bins: Vec<Vec<Bin>> = (0..=top).map(|_| (0..64).map(|_| Mutex::new((HashSet::new(), vec![]))).collect()).collect();
    let add = |a: &Adj, h: Hash| -> bool { let mut b = bins[edges(n, a)][(h.0 & 63) as usize].lock().unwrap(); if b.0.insert(h) { pack(n, a, &mut b.1); true } else { false } };
    let known = |e: usize, h: Hash| -> bool { bins[e][(h.0 & 63) as usize].lock().unwrap().0.contains(&h) };
    for a in start { add(a, canon(n, a)); }
    let (nodes, raw, held) = (AtomicU64::new(0), AtomicU64::new(0), AtomicUsize::new(0)); let mut classes = 0usize; let mut peak = 0; let mut tick = Instant::now(); let mut prof = vec![];
    let cut: usize = std::env::var("CUT").map_or(0, |x| x.parse().unwrap());
    for e in 0..top {
        if cut > 0 && e >= cut { let mut l: Vec<Adj> = vec![]; for q in e..=top { let z = size(n, q); for b in &bins[q] { for p in b.lock().unwrap().1.chunks(z) { l.push(unpack(n, p)) } } }
            let p = std::env::var("SAVE").expect("SAVE=file"); let h = save(&p, n, d, case, &l); println!("RESULT n={} d={} case={} FIRST STAGE below {} edges PART={} LOOK={} classes {} nodes {}: {} waiting states saved to {} check sum {:016x} time {:.1}s", n, d, case, cut, pt, LOOK.load(Ordering::Relaxed), classes, nodes.load(Ordering::Relaxed), l.len(), p, h, t0.elapsed().as_secs_f64()); return [classes as u64, nodes.load(Ordering::Relaxed), 0, peak as u64] }
        let z = size(n, e); let mut part: Vec<u8> = vec![]; let mut want = 0; for b in &bins[e] { let mut g = b.lock().unwrap(); want += g.0.len(); part.append(&mut g.1); g.0 = HashSet::new(); g.1 = vec![]; }
        if part.is_empty() { continue } let np = part.len() / z; assert!(np * z == part.len() && np == want);
        classes += np; prof.push((e, np)); held.fetch_sub(np.min(held.load(Ordering::Relaxed)), Ordering::Relaxed);
        let ix = AtomicUsize::new(0); let done0 = classes - np;
        std::thread::scope(|sc| { for _ in 0..th { std::thread::Builder::new().stack_size(64 << 20).spawn_scoped(sc, || { let mut w = Work::new(); let mut o = vec![];
            loop { let i = ix.fetch_add(1, Ordering::Relaxed); if i >= np { break } o.clear(); expand(c, &unpack(n, &part[i * z..(i + 1) * z]), &mut w, &known, &mut o); raw.fetch_add(o.len() as u64, Ordering::Relaxed);
                for (a, h) in &o { if add(a, *h) { if held.fetch_add(1, Ordering::Relaxed) > maxst { eprintln!("STATE LIMIT REACHED - NOT A PROOF"); std::process::exit(3) } } }
                if w.nodes > 20000 { nodes.fetch_add(w.nodes, Ordering::Relaxed); w.nodes = 0 } }
            nodes.fetch_add(w.nodes, Ordering::Relaxed); }).unwrap(); } });
        let h = held.load(Ordering::Relaxed); peak = peak.max(h);
        if tick.elapsed().as_secs() >= 5 { tick = Instant::now(); eprintln!(" edges {} states {} (before {}) waiting {} nodes {} raw {} {:.1}s", e, np, done0, h, nodes.load(Ordering::Relaxed), raw.load(Ordering::Relaxed), t0.elapsed().as_secs_f64()); }
    }
    let mut sols: Vec<Adj> = vec![]; for b in &bins[top] { for p in b.lock().unwrap().1.chunks(size(n, top)) { sols.push(unpack(n, p)) } }
    for s in &sols { // independent final check: plain BFS from every vertex
        for v in 0..n { assert!(s[v].count_ones() as usize == d && (s[v] >> v) & 1 == 0); let mut b = 1u64 << v; for _ in 0..3 { let mut z = b; bits!(b, u, { z |= s[u]; }); b = z } assert!(b == c.all); } { let h = canon(n, s); println!("GRAPH {:016x}{:016x} {:?}", h.0, h.1, &s[..n]); } }
    println!(" profile (edges:states) {}", prof.iter().map(|x| format!("{}:{}", x.0, x.1)).collect::<Vec<_>>().join(" "));
    println!("RESULT n={} d={} case={} COMPLETE PART={} LOOK={} classes {} raw {} nodes {} peak waiting {} graphs {} time {:.1}s", n, d, case, pt, LOOK.load(Ordering::Relaxed), classes, raw.load(Ordering::Relaxed), nodes.load(Ordering::Relaxed), peak, sols.len(), t0.elapsed().as_secs_f64());
    [classes as u64, nodes.load(Ordering::Relaxed), sols.len() as u64, peak as u64]
}
