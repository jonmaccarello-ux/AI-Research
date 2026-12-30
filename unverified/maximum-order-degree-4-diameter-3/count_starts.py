# Independent count for Lemma 3.3: ways to put k edges between the 12 vertices at distance two from the root of the 4-regular tree,
# up to the 31,104 symmetries of the tree, such that the girth is at least 5, no vertex is on more than k pentagons, all degrees are at most 4
# and the redundancy of each vertex is at most f.  Usage: python count_starts.py [largest k, default 6]
import sys, itertools, numpy as np
K=int(sys.argv[1]) if len(sys.argv)>1 else 6
par=lambda c:(c-5)//3+1                                  # root 0, neighbours 1..4, second neighbours 5..16
E=[(a,b) for a in range(5,17) for b in range(a+1,17) if par(a)!=par(b)]; ix={e:i for i,e in enumerate(E)}
rows=[]
for g in itertools.permutations(range(4)):
    for q in itertools.product(list(itertools.permutations(range(3))),repeat=4):
        m={5+3*i+j:5+3*g[i]+q[i][j] for i in range(4) for j in range(3)}
        rows.append([1<<ix[tuple(sorted((m[a],m[b])))] for a,b in E])
G=np.array(rows,dtype=np.uint64)
canon=lambda S:int(G[:,list(S)].sum(axis=1).min())
def info(S):                                             # (girth>=5, degrees<=4, most pentagons, largest redundancy)
    n=17; A=[set() for _ in range(n)]
    for i in range(1,5): A[0].add(i);A[i].add(0)
    for c in range(5,17): A[c].add(par(c));A[par(c)].add(c)
    for i in S: a,b=E[i];A[a].add(b);A[b].add(a)
    if max(map(len,A))>4: return None
    for a in range(n):
        for b in range(a):
            c=len(A[a]&A[b])
            if c>1 or (c and b in A[a]): return None
    p=[0]*n; r=[0]*n
    for v in range(n):
        W=[(v,)]; lev=[W]
        for _ in range(3): W=[w+(y,) for w in W for y in A[w[-1]] if len(w)<2 or y!=w[-2]]; lev.append(W)
        r[v]=sum(map(len,lev))-len({w[-1] for l in lev for w in l})
        p[v]=sum(1 for i in range(len(lev[2])) for j in range(i) if lev[2][i][2] in A[lev[2][j][2]] and lev[2][i][1]!=lev[2][j][1])
    return max(p),max(r)
for k in range(K+1):
    # add the edges one at a time; the limits (with this k and the largest f = 12) are inherited by subsets
    L={0:()}
    for _ in range(k):
        N={}
        for S in L.values():
            for i in range(54):
                if i in S: continue
                T=S+(i,); c=canon(T)
                if c in N: continue
                q=info(T); N[c]=T if q and q[0]<=k and q[1]<=12 else None
        L={c:T for c,T in N.items() if T}
    R=[info(T)[1] for T in L.values()]
    print(f'k={k}:',' '.join(f'f={f}:{sum(r<=f for r in R)}' for f in range(2*k,13)),flush=True)
