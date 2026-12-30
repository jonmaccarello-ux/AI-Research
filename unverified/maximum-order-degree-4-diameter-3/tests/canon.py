# Canonical form of a small graph (list of neighbour sets) by colour refinement and branching over the first smallest non-trivial cell.
# canon(A) -> (canonical edge tuple, number of automorphisms). Two graphs are isomorphic exactly when the edge tuples are equal:
# the set of leaves of the search is the same for isomorphic graphs (every step depends only on the coloured graph), each leaf is a relabelling
# of the graph, and the smallest relabelled edge list is taken. Leaves with the same edge list differ by an automorphism, so they are counted by it.
def refine(A,c):
    while True:
        s=[(c[v],tuple(sorted(c[w] for w in A[v]))) for v in range(len(A))]
        r={x:i for i,x in enumerate(sorted(set(s)))}; d=[r[x] for x in s]
        if len(r)==len(set(c)): return d
        c=d
def canon(A):
    n=len(A); best=None; cnt=0; todo=[refine(A,[len(a) for a in A])]
    while todo:
        c=todo.pop(); cells={}
        for v in range(n): cells.setdefault(c[v],[]).append(v)
        big=[(len(x),k) for k,x in cells.items() if len(x)>1]
        if not big:
            e=tuple(sorted((min(c[a],c[b]),max(c[a],c[b])) for a in range(n) for b in A[a] if a<b))
            if best is None or e<best: best=e; cnt=1
            elif e==best: cnt+=1
            continue
        for v in cells[min(big)[1]]: d=[2*x+1 for x in c]; d[v]-=1; todo.append(refine(A,d))
    return best,cnt
if __name__=='__main__':      # self-test against networkx on random relabellings and on graphs with an edge pair exchanged
    import random,networkx as nx,time
    r=random.Random(5); t0=time.time(); same=diff=0
    for t in range(150):
        n=r.randrange(10,22); g=nx.random_regular_graph(4,n,seed=r.randrange(10**9)); A=[set(g[v]) for v in range(n)]; p=list(range(n)); r.shuffle(p)
        B=[None]*n
        for v in range(n): B[p[v]]={p[w] for w in A[v]}
        assert canon(A)==canon(B); same+=1
        h=g.copy(); nx.double_edge_swap(h,1,1000,seed=r.randrange(10**9)); C=[set(h[v]) for v in range(n)]
        assert (canon(A)[0]==canon(C)[0])==nx.is_isomorphic(g,h); diff+=1
    for g,k in ((nx.petersen_graph(),120),(nx.cycle_graph(9),18),(nx.cubical_graph(),48),(nx.dodecahedral_graph(),120),(nx.complete_bipartite_graph(4,4),1152)): assert canon([set(g[v]) for v in range(len(g))])[1]==k
    print(f'canon self-test: {same} relabelled pairs equal, {diff} changed pairs agree with networkx, automorphism numbers of 5 known graphs right, {time.time()-t0:.1f}s')
