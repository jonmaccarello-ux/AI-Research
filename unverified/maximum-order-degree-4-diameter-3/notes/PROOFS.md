# Proofs for the search for quartic graphs of diameter at most 3 on 42 to 48 vertices

Independent review, key "math", 24 December 2026. This file proves the mathematical statements on which the search rests.
It does not follow the program text. What the program does is compared with these statements only where that is said.
Section 7 lists the brute-force tests with their measured numbers.

## 0. Conventions

All graphs are simple and live on one fixed vertex set V, |V| = n. For a graph A: N_A(x) is the set of neighbours of x, B_i(x) the set of
vertices at distance at most i from x (so B_0(x) = {x}), and A + E' is A with the edges E' added. "A is contained in G" means
E(A) is a subset of E(G). d is the degree wanted (d = 4; the tests also use d = 3).

A **walk** from v is always *non-backtracking*: v_0 = v, v_1, .., v_l with consecutive vertices adjacent and v_{i+2} different from v_i.
W(v) is the number of walks of length 0, 1, 2, 3 from v, and **r(v) = W(v) - |B_3(v)|**. A shortest path is a walk, so B_3(v) is exactly the
set of end vertices of these walks, and r(v) >= 0 counts the walks that are "wasted".
w_j(v) is the number of walks of length at most j from v: w_0 = 1, w_1 = 1 + deg v, w_2 = 1 + deg v + sum over z in N(v) of (deg z - 1).

A **pentagon** is a 5-cycle; p(v) is the number of pentagons through v.

## 1. Counting walks

**Lemma 1 (r never decreases).** If A is contained in A', then r_A(v) <= r_A'(v) for every v. (No condition on degrees is needed.)

*Proof.* Every walk of A is a walk of A'. For each z in B_3'(v) but not in B_3(v) take a shortest path from v to z in A'. It is a walk of A'
and not one of A, since otherwise z would be in B_3(v). Different z give different walks because the ends differ. So
W' - W >= |B_3'| - |B_3|. []

**Lemma 2 (regularity and the budget).** Let G have maximum degree at most 4, diameter at most 3 and n > 40 vertices. Then G is 4-regular.
For a 4-regular graph on n vertices put f = 53 - n. Then diameter <= 3 <=> r(v) = f for all v <=> r(v) <= f for all v.

*Proof.* From a vertex of degree at most 3 one reaches at most 1 + 3 + 9 + 27 = 40 vertices within distance 3. In a 4-regular graph
W(v) = 1 + 4 + 12 + 36 = 53, so r(v) = f + (n - |B_3(v)|) >= f, with equality exactly when B_3(v) = V. []

**Corollary.** If a partial graph A is contained in a 4-regular graph of diameter at most 3 on n vertices, then r_A(v) <= f for all v.

**Lemma 3 (costs).** Let G be d-regular, d >= 3, and v a vertex.
If v lies on a triangle, r(v) >= 2d; on a 4-cycle, r(v) >= d + 1; on a pentagon, r(v) >= 2; on a hexagon, r(v) >= 1. For d = 4: 8, 5, 2, 1.
If G has girth at least 5, then r(v) >= 2 p(v).

*Proof.* Name a set R of walks from v such that every end of a walk in R is also the end of a walk outside R. Then |B_3(v)| <= W(v) - |R|, so r(v) >= |R|.
* Triangle v a b: R = all walks that begin v,a,b or v,b,a; there are 2(1 + (d-1)) = 2d. The end of vab is the end of vb. The end z (not a) of vabz is
  v itself or the end of the walk vbz, which is not in R. The same with a and b exchanged.
* 4-cycle v a c b: R = { vbc } with its d - 1 continuations vbcz (z not b), and vacb; |R| = d + 1. The end of vbc is the end of vac; the end of vbcz is
  that of vacz if z is not a, and that of va if z = a; the end of vacb is that of vb.
* Pentagon v a c e b: R = { vace, vbec }; e is the end of vbe and c the end of vac.
* Hexagon v a c w e b: R = { vacw }; w is the end of vbew.
* Girth >= 5: every vertex c at distance 2 from v has exactly one parent a_c (common neighbour with v). The pentagons through v correspond to the edges ce between
  two vertices at distance 2 (their parents differ, there is no triangle). Take for each such edge the walks v a_c c e and v a_e e c. These 2p(v) walks are all different,
  and each ends in a vertex at distance 2, which is the end of a walk of length 2. []

**Consequence (which cases are needed).** c3 needs f >= 8, c4 needs f >= 5, p_k needs 2k <= f.

| n | 48 | 47 | 46 | 45 | 44 | 43 | 42 |
|---|---|---|---|---|---|---|---|
| f | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
| triangle (c3) | no | no | no | yes | yes | yes | yes |
| 4-cycle, no triangle (c4) | yes | yes | yes | yes | yes | yes | yes |
| girth >= 5: k = 0 .. | 2 | 3 | 3 | 4 | 4 | 5 | 5 |

## 2. The case split covers every graph

Let G be 4-regular with diameter at most 3 on n vertices, 42 <= n <= 48.

**2.1 By girth.** (c3) If G has a triangle 0 1 2, the other two neighbours of 0 can be called 3, 4. This is the start picture.
(c4) If G has no triangle but a 4-cycle 0 1 2 3, then 2 is not a neighbour of 0, so the other two neighbours of 0 are new vertices 4, 5. This is the start picture.
(p_k) Otherwise the girth is at least 5. Let k = max p(v); by Lemma 3, k <= f/2. Some vertex has p = k ("full" vertex); call it 0. So c3, c4, p_0, .., p_[f/2] cover everything;
p_0 is girth at least 6.

**2.2 Splitting c4.** Let Q be the set of 4-cycles of a triangle-free graph G, Q not empty. Exactly one of these holds: |Q| = 1 (**c4s**); two different members of Q share a vertex
(**m0**); the members of Q are pairwise vertex-disjoint, |Q| >= 2, and the smallest distance D between two of them is at least 1 (**m_D**). Since the diameter is at most 3,
D is 1, 2 or 3. In case m_D take a shortest path between two 4-cycles at distance D. Its D - 1 inner vertices lie on neither of the two (a shorter path would exist), so the start picture, two
disjoint 4-cycles joined by a path of length D, is present. Two different 4-cycles never share a vertex and are never closer than D. So c4 = c4s + m0 + m1 + m2 + m3.

**Lemma 4 (the three pictures of m0).** Let G be triangle-free and 4-regular with a vertex on two different 4-cycles. Then some vertex 0 has its four neighbours numbered 1, 2, 3, 4 such that
one of these holds, where 5 and 6 are different vertices, not neighbours of 0:
(i) 5 is adjacent to 1, 2 and 6 to 2, 3; (ii) 5 is adjacent to 1, 2, 3; (iii) 5 is adjacent to 1, 2 and 6 to 3, 4.

*Proof.* A 4-cycle through v is a pair {a,b} of neighbours of v together with another common neighbour c of a and b; c is not adjacent to v, as there is no triangle.
Let ({a,b},c) and ({a',b'},c') be different.
Same pair: then c, c' differ and a has the neighbours v, c, c', all adjacent to b. This is (ii) with a as vertex 0 and b as vertex 5.
Pairs with exactly one common member, {a,b} and {b,b'}: c = c' gives (ii), c different from c' gives (i). Disjoint pairs: c = c' contains (ii), c different from c' gives (iii). []

(For d = 3 two pairs of neighbours always meet, so (i) and (ii) are enough.)

**2.3 Start pictures of p_k.** In girth >= 5 the 12 second neighbours of 0 are different and the pentagons through 0 are the edges between them (proof of Lemma 3). So G contains the tree
0; 4 neighbours; 12 second neighbours, together with *exactly* k edges among the 12. This subgraph has girth >= 5, p <= k and r <= f everywhere, because G has (Lemma 1; p only grows).
All such pictures are found by adding one edge at a time and keeping one from each isomorphism class with fixed root: a valid set of k edges minus one edge is a valid set of k - 1 edges, and an
isomorphism from E to E' that fixes the root carries E + e to E' + e'.
Their number is 1, 4, 13, 40, 123 for k = 1, .., 5 (the same for every f from 2k to 11). This was checked by orbit counting: Section 7.

**2.4 Types.** For a vertex v let U_v be the union of all pentagons through v. The *type* of v is some isomorphism invariant of the pair (U_v, v).
It must not see anything outside U_v; in particular it must not count neighbours of v that lie on no pentagon with v.
(The invariant `sig` of the program sums over neighbours of v with at least one such edge below them, over the edges between second neighbours, and over pairs of such edges. All of this lies in U_v.)

**Lemma 5 (a type is final).** Let A be contained in G and p_A(v) = p_G(v). Then v has the same type in A and in G, even if v or its neighbours do not have all their edges in A.

*Proof.* The set of pentagons of A through v is contained in that of G. The two are finite and have the same size, so they are equal, and U_v is the same graph. []

**Proposition 6 (typed runs).** List the types of the roots of all start pictures of p_k in any order t_1, .., t_m. Let run i start from the pictures of type t_i and forbid every vertex v with p(v) = k and type
t_1, .., t_{i-1}. Then every graph G of case p_k belongs to exactly one run and contains one of its start pictures.

*Proof.* Every full vertex v of G has a neighbourhood picture that is one of the start pictures up to isomorphism (2.3), and by Lemma 5, applied to the picture inside G, its type in G is the type of that picture. So it is in the list. Let i be the
least index of a type of a full vertex of G. Then G has a full vertex of type t_i, hence a start picture of run i, and no full vertex of an earlier type. In an earlier run it has no start picture, in a later run it is forbidden. []

If two different pictures share a type, or two types share a hash value, the pictures are put into the same run and forbidden together. This does no harm.
Also Lemma 5 shows that a partial graph with p_A(v) = k and an early type may be discarded at once, provided p <= k is required everywhere.

## 3. Rules that treat all vertices literally

### 3.1 Limits, candidates, completions

The **limits** of a case are: degrees <= d; r(u) <= f for all u; girth >= g; in p_k: p(u) <= k for all u; in c4s: at most one 4-cycle; in m_D: 4-cycles pairwise vertex-disjoint and at distance >= D; in a typed run: no vertex
with p = k and a forbidden type.

**Lemma 7.** If G satisfies the limits, so does every graph A contained in G.

*Proof.* Degrees, girth and p are clear, r is Lemma 1. The 4-cycles of A are 4-cycles of G, and distances in A are at least those in G. If p_A(v) = k then k <= p_G(v) <= k, and the type of v is the same in G (Lemma 5). []

A **completion** of a partial graph A is a graph G of the case (d-regular, diameter <= 3, satisfying the limits) that contains A. By Lemma 7: *if A + E' breaks a limit, no completion of A contains all of E'.* (*)

A **state** is a pair (A, C), where C is a set of non-edges of A, the *candidates*, with

> (I) every completion G of A satisfies E(G) - E(A) inside C.

C(x) denotes the candidates at x. At the start C is the set of all non-edges. **Dead** means that A has no completion. A rule may delete a pair from C if no completion contains it, and may add an edge to A if every completion contains it. Both keep (I) and the set of completions.

**R1.** If A + xy breaks a limit, delete xy. Correct by (*).

**R2.** Let x have m = d - deg_A(x) > 0 missing edges. Every completion uses exactly m candidates at x. So |C(x)| < m means dead, and |C(x)| = m means that all are forced.
A vertex with m = 0 has no candidates.

**Lemma 8 (exact effect of one edge).** Let xy be a non-edge of A, and let a_i(u,x) be the number of walks of length i from u to x in A (a_0(x,x) = 1). Then r increases at u by

inc_xy(u) = sum_{i=0..2} [ a_i(u,x) w_{2-i}(y) + a_i(u,y) w_{2-i}(x) ] - | (M_x + M_y) - B_3(u) |,

where M_x = B_{2-i}(y) for the smallest i with a_i(u,x) > 0 (empty if there is none), M_y the same with x and y exchanged, and + means union.

*Proof.* A walk of length at most 3 uses the new edge at most once (Lemma 9 below). So a new walk that crosses from x to y is an old walk of length i from u to x, the step xy, and an old walk of length at most 2 - i from y. Any such combination is non-backtracking, since xy is not an
old edge. The ends form B_{2-i}(y). The other direction is the same. []

If the girth is at least 5 and x, y are at distance at least 4, then no u is counted from both sides except those at distance 2 from both, and the formula becomes: at x: w_2(y) - |B_2(y) - B_3(x)|; at u in N(x): 1 + deg y - |B_1(y) - B_3(u)|;
at t at distance 2 from x: 1 if y is in B_3(t), else 0; the same with x, y exchanged, and the two contributions are added.

### 3.2 R4: all missing edges of one vertex together

Let S be a set of vertices not adjacent to x in A, x not in S, and A_S = A + { xy : y in S }. The edges xy, y in S, are called new.

**Lemma 9.** A walk of length at most 3 in A_S uses each new edge at most once and at most two new edges altogether.

*Proof.* Two consecutive steps along the same edge would be backtracking. If the first and the third step used the same edge, {v_0,v_1} = {v_2,v_3}, then v_2 = v_0 (backtracking) or v_2 = v_1 (impossible). If all three steps were new edges,
the middle one contains x, say x = v_1; the third edge v_2 v_3 must contain x too, so v_3 = x = v_1, backtracking. The case x = v_2 is symmetric (v_0 = x). []

**Theorem 10 (increases add up).** For every vertex u and every set T of walks from u in A_S that use two new edges,

r_{A_S}(u) >= r_A(u) + sum_{y in S} inc_xy(u) + |T| - |ends(T) - Z|,  where Z = B_3(u) + (union over y in S of N_y),

all balls are taken in A, and N_y is the set of vertices that are in the 3-ball of u in A + xy but not in A.

*Proof.* Let P_0 be the walks of A from u, P_y the walks using the new edge xy and no other new edge, P_2 the walks using two new edges. By Lemma 9 these families are disjoint and contain all walks of A_S from u of length <= 3. P_0 together with P_y is the set of
walks of A + xy, so inc_xy(u) = |P_y| - |N_y|. The 3-ball of u in A_S is the union of Z and ends(P_2). Therefore
r_{A_S}(u) - r_A(u) = sum |P_y| + |P_2| - |(union of the N_y) + (ends(P_2) - Z)| >= sum (|P_y| - |N_y|) + |P_2| - |ends(P_2) - Z|.
Finally |P_2| - |ends(P_2) - Z| >= |T| - |ends(T) - Z|, because each walk in P_2 but not in T adds at most one end. []

In words: walks through different new edges are different; the vertices they newly reach may coincide, which only makes the true increase larger; a walk through two new edges counts fully as soon as its end is reached anyway.

**Consequences used as tests.** For a completion G of A let S = N_G(x) - N_A(x). Then A_S is contained in G, so all limits hold in A_S, in particular r_{A_S}(u) <= f. Hence each of the following is *necessary* for S:

(a) *Short cycles.* Two members y, z of S at distance e in A close a cycle of length at most e + 2 with x. So with girth >= g their distance is at least g - 2. In c4s (the 4-cycle is already in A) their distance is at least 3. In m_D distance 2 is impossible if x, y or z already lies on a 4-cycle: it would lie on two.

(b) *All u:* r(u) + sum_{y in S} inc_xy(u) <= f. (T empty.)

(c) *At x:* r_{A_S}(x) = r(x) + sum_{y in S} w_2(y) + 2 q + h - |(union of the B_2(y), y in S) - B_3(x)|, where q is the number of adjacent pairs in S and h = sum_{y in S} |N(x) and N(y) in common|.
*Proof.* Walks whose first step is new, x to y: then an old walk of length <= 2 from y, or y, z, x with z in S adjacent to y in A (one for each ordered adjacent pair). Walks whose first step is old, x to u: they can use a new edge only as x, u, y, x with u a common old neighbour of x and y; there are h of them.
A shortest path from x does not return to x, so it uses a new edge only as its first step, which gives the ball. []
If h is left out, a lower bound remains, so the test is still necessary. h = 0 whenever A_S has no triangle.

(d) *At y in S:* r(y) + inc_xy(y) + sum_{z in S, z not y} (1 + deg z - |B_1(z) - (B_3(y) + B_2(x))|) <= f.
*Proof.* Theorem 10 for the vertex u = y, with T = all walks y,x,z and y,x,z,z' (z in S, z not y, z' in N_A(z)). For fixed z these are 1 + deg z walks with ends B_1(z). The set Z contains B_3(y) and the 3-ball of y in A + xy, that is B_3(y) + B_2(x). The inc terms of the other new edges are >= 0 by Lemma 1 and are left out. []

(e) *At u in N_A(y), y in S:* r(u) + sum_{z in S} inc_xz(u) + |{ z in S : z not y, z in B_3(u) }| <= f. *Proof.* Theorem 10 with T = the walks u,y,x,z with z in B_3(u); all their ends are in Z. (z = u is allowed: then the walk is closed.) []

(f) *Pentagons.* p_{A_S}(u) = p(u) + (sum over y in S of the increase of p(u) caused by xy alone) + (number of paths y,g,h,z of length 3 in A - x with y, z in S and u in {x,y,g,h,z}).
*Proof.* A cycle contains no, one or two of the new edges, as all of them contain x. [] So p(u) plus any part of these terms must be <= k.

Every test that S must pass may also be applied to a subset S' of S with at least two members: A_S' is contained in A_S. A pair {y,z} that fails at x in A also fails in every larger graph in which y and z are still missing at x.

**R4.** A set S of m = d - deg_A(x) candidates at x is called *admissible* if it passes a fixed collection of necessary tests of this kind and meets all demands of 3.3. For every completion G the set N_G(x) - N_A(x) is admissible. So: no admissible set = dead; a candidate in no admissible set can be deleted; a candidate in every admissible set is forced.
Leaving out tests or demands only enlarges the family of admissible sets, which is harmless. A listing that was cut short must not be used for any of these conclusions.

### 3.3 R6 and R7: demands

Write K(u) = N_A(u) + C(u) (present or possible neighbours). For x, u let H_x be the graph with edge set E(A) + C and the vertex x removed, and let T(x,u) be the set of vertices at distance at most 2 from u in H_x.

**Lemma 11 (R6).** Let G be a completion of A and let x, u have distance greater than 3 in A. Then N_G(x) contains a member of T(x,u). So if N_A(x) has no member in T(x,u), the set N_G(x) - N_A(x) meets D = C(x) and T(x,u) in common.

*Proof.* Take a shortest path x, t, .., u in G. The part from t to u has length at most 2, avoids x, and by (I) all its edges are in E(A) + C. [] D empty: dead. D = {t}: xt is forced. Otherwise D is a **demand** at x.

(In terms of neighbourhoods: if u is not a candidate of x, T(x,u) consists of u, K(u) and all K(v), v in K(u), without x. If u is a candidate of x, a vertex t outside K(u) + {u} must have a middle vertex v different from x: at least two middle vertices, or one and t not in K(x).
A larger set than T(x,u) would give a weaker and still correct demand.)

*Remark.* A rule R3 is mentioned in the comments of the program: if u and all its neighbours are saturated, a vertex x at distance greater than 3 needs a new edge to a vertex at distance 2 from u. This is a special case of R6: then K(u) = N_A(u) and K(v) = N_A(v) for v in N_A(u), so T(x,u) = B_2(u), and the only unsaturated vertices in it are at distance 2 from u.

**Lemma 12 (R7).** Let x, u have distance greater than 3 in A, let no candidate of x be in T(x,u), and let exactly one present neighbour s of x be in T(x,u). Put P = N_A(s) and K(u) in common, and Q = C(s) and (K(u) + {u}) in common. Let G be a completion. Then
(1) N_G(s) - N_A(s) meets Q, or some t in P has tu in E(G) - E(A).
(2) If P is empty, N_G(s) - N_A(s) meets Q. So Q is a demand at s; if Q is empty: dead; if Q = {t}: st is forced.
(3) If Q is empty and P = {t}, the edge tu is forced.

*Proof.* u is not a candidate of x (otherwise u would be a candidate in T(x,u)), and xu is not an edge. So x is not in K(u), hence not in P. By Lemma 11 the path from x to u in G starts with s, since the only other possibility is excluded: every member of N_G(x) is a present neighbour or a candidate. So G has a path of length <= 2 from s to u that avoids x.
As dist_A(x,u) > 3 and xs is in A, dist_A(s,u) >= 3. Thus s is not u and su is not an edge of A. Either su is an edge of G; then u is a new neighbour of s and lies in Q. Or the path is s, t, u. If st is new, t is a new neighbour of s, t is in K(u), so t is in Q.
If st is in A, then t is in P, and tu is not in A because dist_A(s,u) >= 3; so tu is in E(G) - E(A). This proves (1); (2) and (3) follow. []

No case distinction is needed for special vertices: x or u may be untouched, u may be saturated, s may be saturated (then C(s) and Q are empty). If P and Q are both nonempty, or |P| >= 2, nothing is concluded.
s and t are never untouched before the step, but Q may contain untouched vertices, and u itself may be one. That is treated in Section 4.

## 4. Untouched vertices

Let F be the set of vertices of degree 0 in A, and |F| >= 2. (For |F| <= 1 there is nothing to say.) A permutation s of F, extended by the identity, acts on all graphs on V. s(A) = A, and a case is closed under isomorphism, so **s maps completions of A to completions of A**.

For a vertex x put F_x = F - {x} and U_x = C(x) and F_x in common (the untouched candidates at x). Fix an order of V. A set S of candidates of x is in **normal form** if it contains, together with an element of U_x, all smaller elements of U_x.

**Lemma 13 (normal form).** Let (I) hold and let G be a completion of A. There is a permutation s of F_x such that s(G) is a completion whose set at x, N_{s(G)}(x) - N_A(x) = s(N_G(x) - N_A(x)), is in normal form. If x has a neighbour in F_x in G, this set contains the smallest element of U_x.

*Proof.* Let j be the number of neighbours of x in G that lie in F_x, and let s carry them to the j smallest elements of F_x. s(G) is a completion, so by (I) these j elements are candidates of x. So they are also the j smallest elements of U_x. []

**Proposition 14 (one representative for all).** Let (I) hold, and let L be the family of admissible sets in normal form at x (R4; the tests and demands are conditions that hold for *every* completion).
(1) If L is empty, A is dead.
(2) If y in C(x) - F_x lies in no member of L, no completion contains xy.
(3) If the smallest element of U_x lies in no member of L, no completion has an edge between x and F_x.
(4) If y in C(x) - F_x lies in every member of L, every completion contains xy.
(5) If x is in F, then (2), (3), (4) hold for every other member x' of F as well: x'y is in no completion; there is no edge inside F in any completion; x'y is in every completion.

*Proof.* Let G be a completion and s as in Lemma 13. s(G) is a completion too, so its set at x is admissible (R4) and in normal form, that is, a member of L. This gives (1).
If xy is in G and y is not in F_x, then y = s(y) is in this member of L: (2). If y lies in every member of L, it is in s(N_G(x)), so in N_G(x): (4). If G has an edge from x to F_x, this member contains the smallest element of U_x: (3).
(5): let q be the transposition of x and x'. q(G) is a completion. For y outside F, x'y is in G if and only if xy is in q(G); an edge of G inside F at x' becomes an edge of q(G) inside F at x. []

So one untouched vertex is enough as representative, both as the vertex x that is examined and as the candidate y that is tested. Two warnings, both confirmed by tests in Section 7: in (3) one must look at the *smallest* untouched candidate only (larger ones may be missing from L although completions use them), and (4) must not be applied to members of F_x.

*Remark (symmetry of C).* If the rules delete pairs as in (2), (3), (5), they delete whole orbits under the permutations of F, and R1 does so too, because A + xy and A + s(x)s(y) are isomorphic. So C stays invariant under all permutations of F: C(x) contains all of F_x or nothing of it, and so on. When edges are added, F only shrinks. This invariance holds in the
program (Section 7), but the proofs above need only (I).

**Demands and untouched vertices.** By Lemmas 11 and 12 a demand D at x holds for every completion, hence also for s(G). So filtering the sets in normal form by all demands, literally as they are, is correct. A demand may also be enlarged; call D *symmetric* if it contains all of U_x or nothing of it, and replace each demand D that contains a member of U_x by D + U_x.
This is needed as soon as (i) the list of demands is bounded and some are dropped, or (ii) sets are listed by running through the members of a demand:

**Lemma 15 (listing through a demand).** Let all demands at x be symmetric. Consider the recursion with nodes (T, L), T the chosen set, L the allowed set, T and L disjoint, starting with (empty, C(x)). At a node with |T| < m choose B: if some demand D does not meet T, then B = D and L in common for one such D, or, if |T| = m - 1, the intersection of L with all such D;
if every demand meets T, then B = L. For each y in B in increasing order: if y is in U_x and some smaller element of U_x is not in T, skip y; otherwise visit (T + {y}, L - {z in B : z <= y}). Then every set S in normal form with m elements that meets all demands is reached, exactly once.

*Proof.* Invariant: T is contained in S and S in T + L. If |T| < m, then S - T is a nonempty subset of L, and S meets B: clear for B = L; if D does not meet T, then S - T meets D; if S - T has only one element, this element lies in every such D. Let y be the smallest element of S and B in common.
Then S is contained in T + {y} + (L - {z in B : z <= y}), so S is reached below y, and not below any other element of B: a smaller one is not in S, and below a larger one y is no longer allowed. It remains to see that y is not skipped. Suppose y is in U_x and z < y is another member of U_x, z not in T. As S is in normal form, z is in S, so z is in L.
B is L or an intersection of L with symmetric sets that contain y; so z is in B. Then z is a smaller element of S and B in common, a contradiction. []

The same proof covers the variants used by a search for a single set: start with T = {y0} and L = C(x) - {y0}, where y0 is outside F_x or is the smallest element of U_x (all sets in normal form that contain y0); and remove from L at the start some elements outside F_x, or all of U_x (all sets in normal form that avoid them).
Pruning a node when T fails one of the necessary tests is correct, because every S below it contains T.

**Symmetry is really needed.** Let U_x = {1 < 2}, v outside F_x, m = 2, C(x) = {1, 2, v}, and let {1, v} and {2, v} be demands at x. The set {1, 2} is in normal form and meets both. If only {2, v} is kept, the recursion takes B = {2, v}, skips 2 because 1 is not in T, and below v finds only sets that contain v. The set {1, 2} is lost.
Such demands do occur: if u is untouched, R7 may give at s the demand {u} + (C(s) and K(u) in common), one for each untouched u. With the whole list nothing goes wrong (the copy with the smallest u comes first), but a bounded list may keep only a wrong one. This was the gap of the versions before `w21`; there every demand is now made symmetric.

## 5. Branching, look-ahead, merging

**Proposition 16 (children).** Let (I) hold for (A,C), let x be an unsaturated vertex, and L the complete family of admissible sets in normal form at x (if there are several untouched vertices, it is enough to consider one of them as x, because they are equivalent).
For every completion G of A some isomorphic copy s(G) is a completion of a *child* A + { xy : y in S }, S in L. With C' = C without all pairs at x, each child satisfies (I).

*Proof.* Take s as in Lemma 13 and S = N_{s(G)}(x) - N_A(x). Every completion of a child is a completion of A, in which x has no further neighbours; so its other new edges are in C'. []

So the following is allowed for *one* vertex x whose list is complete: drop every child that is dead; if none is left, A is dead; if one is left, continue with it (and with its candidate set) in place of A; otherwise replace A by the remaining children, one from each isomorphism class.
Looking at several vertices and then keeping the children of only one of them is correct, since the children of each single vertex are enough. If at some vertex no child survives, A is dead, whatever the other vertices say. A vertex whose list was cut short, or whose examination was abandoned, must not be used at all.

**Theorem 17 (the search finds everything).** Let K be a case (closed under isomorphism, given by start pictures and limits). Let M_e, e = 0, 1, .., 2n, be stores of graphs with e edges, at first containing the start pictures. For e = 0, 1, .., 2n - 1 in this order, process every A in M_e: apply rules, single-child steps and at most one branching, and put every
resulting graph B (it has more edges than A) into its store, unless an isomorphic graph is already there. Then at the end every graph G of K is isomorphic to a member of M_2n.

*Proof.* Say that A *leads to* G if some completion of A is isomorphic to G. G contains a start picture, so some stored A leads to G. Graphs are put into M_e only while stores with fewer than e edges are processed, so M_e is complete when its turn comes and every graph ever put into it is processed. Take a graph A, ever stored, that leads to G and has the largest possible number e of edges. If e < 2n, then A was processed. Its completion isomorphic to G shows that A was not found dead, and by Section 3, 4 and
Proposition 16 one of the resulting graphs B leads to G. B has more edges than A, because every step adds at least one edge. B or a graph isomorphic to B is in the store with the number of edges of B, and it leads to G too. This contradicts the choice of A. So e = 2n, and a graph with 2n edges that leads to G is isomorphic to G. []

**No circular covering.** "A is covered by B" is only used in the form: B, or a stored graph isomorphic to it, comes from A by adding at least one edge. Isomorphic graphs have equally many edges. So the number of edges increases strictly along every chain of coverings, and a cycle is impossible.
A child is compared only with graphs in the store of *its own* number of edges, which is larger than the number being processed; that store has not been processed yet, so whatever is found there will still be expanded, from the bare graph and with a full candidate set. This also holds for several threads working on the same M_e, and when the choice of the branching vertex depends on which children are
already stored: that choice is free. If the start pictures (or all waiting states after a first stage) are divided into parts and each part is searched with its own stores, the union of the results is complete, by the same proof applied to each part.

**Labels.** States are merged when a 128-bit hash of an explicitly relabelled adjacency matrix agrees. Isomorphic graphs may get different labels (then one of them is redundant). Different labels for the same graph do no harm. Non-isomorphic graphs with the same label would be a real loss; this can only happen through a hash collision, and is excluded only with overwhelming probability.

## 6. Conclusion

**Theorem 18.** Suppose that for an order n with 42 <= n <= 48 the search described above, with rules that are instances of Sections 3 to 5, ends without a graph for each case that Section 1 lists for n (c4 may be replaced by c4s, m0, m1, m2, m3, and p_k by all its typed runs). Then there is no graph with maximum degree at most 4 and diameter at most 3 on n vertices.

*Proof.* Such a graph would be 4-regular (Lemma 2), would belong to one of the cases (Section 2), and would have been found (Theorem 17). []

What this file does not prove: that the program carries out exactly these rules, and that the runs were made and finished as reported.

## 7. Tests by brute force

All scripts are in `ideas/math/rev/`. They were written for this review from the statements above, except the generator of the lists of all regular graphs (`ideas/math/lists.rs`, by an earlier reviewer; read before use) and the known graphs used as seeds. "Literal" means computed from the definitions (walks listed one by one, distances by breadth-first search, all completions listed by plain backtracking). No test contradicted a statement of this file.

| Statement | Script | What was compared | Result |
|---|---|---|---|
| Lemma 1 | `t1_basic.py` | random graphs with maximum degree up to 6 plus one edge, 39,098 vertices | r never fell; it stayed equal 23,711 times |
| Lemma 2, 3 | `t1_basic.py`, `t1b_costs.py` | 2,500 random cubic and quartic graphs on up to 22 vertices; 60 quartic ones on 120 to 300 vertices | bounds hold and are attained: smallest r seen with a triangle 8, a 4-cycle 5, two 4-cycles at one vertex 10, k pentagons 2k (k = 1..5), a hexagon 1 |
| Section 2.2, Lemma 4 | `t5_pictures.py` | all 54 triangle-free unions of two 4-cycles through a common vertex; 12,414 random triangle-free regular graphs of diameter at most 3 with a 4-cycle | one of the three pictures is always there; every graph is in exactly one of c4s, m0..m3 and contains the start picture of its case |
| Section 2.3 | `t6_starts.py`, `pic.rs` | pictures up to isomorphism against a direct count of all labelled ones | k = 1..5: 1, 4, 13, 40, 123 pictures; their orbits have 54, 1,323, 19,368, 187,920, 1,268,784 members in all, exactly the numbers of valid labelled pictures (the same for every f from 2k to 11). `sig` gives 1, 4, 13, 33, 76 types. The logs in `runs/` show the same numbers of start states and types |
| Lemma 5 | `t4_sig.py` | 31,287 pairs (A inside G, girth at least 5, same pentagons through v), k up to 14 | type unchanged. An invariant that also counts the pentagon-free neighbours of v changed 2,723 times |
| Lemmas 8 to 10, tests (a) to (f) | `t2_super.py` | 55,218 random stars (d = 3, 4; girth 3 to 6), 735,517 vertices u | no bound violated; the true increase is larger than the sum of single increases 182,763 times; two-edge walks add something 139,635 times and give the exact value 85,668 times; closed forms of inc exact for 130,680 edges; pentagon counts exact in 13,413 stars; formula (c) exact, with h > 0 in 14,358 stars |
| Lemmas 11, 12 | `t3_demands.py` | 32,565 partial graphs inside graphs of diameter at most 3 with arbitrary candidate relations containing the missing edges; 2,010,962 pairs x, u | 1,039,614 demands R6, 8,269 demands R7, 64,716 forced edges: all agree with the hidden graph; the closed form with "one or two middle vertices" always equals the literal set |
| Promise of m1..m3 | `t7_pairrule.py` | the rule of `w21` for one new edge (111,402 edges) and for two new edges at one vertex (2,561 rejected pairs) against a list of all 4-cycles and their distances | the rule for one edge agrees with the definition in every case, both ways; every rejected pair really breaks the promise |
| Sections 3 to 5 together | `lit.rs fuzz` | the rules carried out literally, on 94,054 random states (55,238 with two or more untouched vertices) of orders 8 to 41, 439,949 states in all along the way; after every step the conclusion is compared with **all** completions (41.7 million) | no contradiction: full lists of demands, or only one or two random demands kept at each vertex, sets filtered or listed as in Lemma 15 |
| Section 4 without symmetry of C | `lit.rs fuzz`, `ASYM=1` | 2,545 states with a candidate relation that is not invariant | no contradiction |
| Theorem 17 | `lit.rs search` | complete searches with the literal rules, two settings, cases c3, c4, c4s, m0..m3, p_k (typed, random order of the types), d = 3 with n = 8, 10, .., 22 and d = 4 with n = 9, 10 | all 145 runs give exactly the graphs of the lists. For d = 3, n <= 14 (5, 16, 34, 34 graphs) and d = 4, n = 9, 10 (16, 59 graphs) the lists come from that generator; for n = 16, 18, 20 they are the 14, 1, 1 graphs known before, for n = 22 the list is empty |
| Theorem 18, some real cases | `lit2.rs search` | complete searches of 48 c4, 47 c4, 45 c3, 43 m3, 42 m3 with the literal rules (no code in common with the engines) | no graph, in agreement with the engines (5, 63, 14, 50, 183 stored classes; 1,172, 3,844, 1,297, 1,549, 5,127 nodes) |
| Hypotheses of Section 4 inside the engines | `iw21.rs`, `iw25.rs` (made by `mkinst.py`: the engines plus assertions) | 23 complete runs, among them orders 48 to 45 with case c4 or c3, 48 p2t, 47 p3t, 43 and 42 with m0, m3. Asserted: C is invariant under all permutations of F; the list returned for a vertex contains every set in normal form (sets listed naively) that meets the demands and passes the engine's own test together with all its subsets | no assertion failed in 133,626 symmetry checks and 62,952 lists with 1,613,624 sets; 27,991 of the lists had two or more untouched candidates |

**Wrong rules that were tried on purpose.** All of these were noticed: R7 forgets that u itself can be the new neighbour of s; R7 forces tu although Q is not empty; untouched vertices that occur in no set in normal form are deleted one by one; an untouched vertex that occurs in every set in normal form is forced; demands not symmetric with only one demand kept.
The last fault is rare. In 3,697 ordinary random states it did nothing; with states made for it (untouched vertices that are neighbours of one vertex) it lost completions within seconds in each of four orders, and the rule with symmetric demands lost none in 3,118 such states.
