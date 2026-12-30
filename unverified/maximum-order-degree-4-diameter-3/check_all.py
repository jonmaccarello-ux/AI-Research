# python check_all.py   (Python 3.8 or newer, no packages, a few seconds)
# 1. checks the 16 graphs of order 41 from their edge lists;  2. reads the logs of both programs, checks that every case needed for each order was completed
# without finding a graph, and prints the two tables of the paper from the logs.  It does not repeat the search: see README.md for that.
import re,glob,hashlib,os,sys
from collections import Counter
os.chdir(os.path.dirname(os.path.abspath(__file__))); bad=[]
def need(ok,what):
    if not ok: bad.append(what); print('PROBLEM:',what)
# ---------- 1. graphs ----------
def info(A):
    n=len(A); D=[]
    for s in range(n):
        d={s:0}; q=[s]
        for x in q:
            for y in A[x]:
                if y not in d: d[y]=d[x]+1; q.append(y)
        D.append(max(d.values()) if len(d)==n else 99)
    return max(map(len,A)),max(D)
def colours(A,c):
    for _ in range(len(A)): 
        c2=[(c[v],tuple(sorted(c[u] for u in A[v]))) for v in range(len(A))]; ix={k:i for i,k in enumerate(sorted(set(c2)))}; c2=[ix[k] for k in c2]
        if len(set(c2))==len(set(c)): return c2
        c=c2
    return c
def canon(A,c=None):          # smallest adjacency list over all refinements: a canonical form (the graphs have small symmetry groups)
    c=colours(A,c or [0]*len(A)); m=Counter(c); t=[k for k in m if m[k]>1]
    if not t: return tuple(sorted(tuple(sorted((c[a],c[b]))) for a in range(len(A)) for b in A[a] if a<b))
    k=min(t,key=lambda k:(m[k],k)); return min(canon(A,[2*x+(1 if v==w else 0) for v,x in enumerate(c)]) for w in range(len(A)) if c[w]==k)
forms={}
for f in ('graphs41_triangle.txt','graphs41_other.txt'):
    for l in open('graphs/'+f,encoding='utf-8'):
        e=re.findall(r'(\d+)-(\d+)',l)
        if not re.match(r'\s*\d+-\d+ \d+-\d+',l): continue
        A=[set() for _ in range(41)]
        for a,b in e: A[int(a)].add(int(b)); A[int(b)].add(int(a))
        g=info(A); tri=sum(len(A[a]&A[b]) for a in range(41) for b in A[a])//6
        need(g==(4,3) and len(set(e))==82,f'{f}: a graph has (maximum degree, diameter) = {g}'); need((tri>0)==('triangle.' in f),f'{f}: triangles'); forms[canon(A)]=f
c=Counter(forms.values()); print('graphs of order 41, maximum degree 4, diameter 3, pairwise not isomorphic:',c['graphs41_triangle.txt'],'with a triangle,',c['graphs41_other.txt'],'without'); need(c['graphs41_triangle.txt']==10 and c['graphs41_other.txt']==6,'number of graphs')
# ---------- 2. logs ----------
cases=lambda n:(['c3'] if 53-n>=8 else [])+(['c4'] if 53-n>=5 else [])+[f'p{k}' for k in range((53-n)//2+1)]
START={0:1,1:1,2:4,3:13,4:40,5:123,6:363}; TYPES={2:4,3:13,4:33}
sha=lambda p:hashlib.sha256(open(p,'rb').read()).hexdigest()
def B(n,c,t):                  # one log of program B: right source, right limits, complete, nothing undecided
    p=f'programB/logs/{t}_n{n}_{c}.log'
    if not os.path.exists(p): return None
    s=open(p,encoding='utf-8',errors='replace').read(); src=set(re.findall(r'# source \S+ sha256=(\w+)',s)); need(src=={sha(f'programB/star_{t}.rs')},p+': source hash')
    k=int(c[1:]) if c[0]=='p' else None; L=dict(c3=(1,3,255,0,0),c4=(1,4,255,0,0),q1=(1,5,255,15,0),v2=(3,4,255,0,0),d1=(1,4,255,0,1),d2=(1,4,255,0,2),d3=(1,4,255,0,3))
    st,g,km,qu,qm=(START[k],5 if k else 6,k or 255,0,0) if k is not None else L[c]
    q=re.findall(r'^settings: case (\w+) with (\d+) start graph\(s\), Cfg \{ (.*) \}$',s,re.M); need(bool(q),p+': no settings')
    for x,w,y in q:
        v=dict(re.findall(r'(\w+): (\w+)',y)); ok=x==c and int(w)==st and [int(v[z]) for z in ('n','d','f','girth','kmax','fault')]==[n,4,53-n,g,km,0] and v['slow']=='false' and int(v['all'])==2**n-1
        if t=='f2': ok&=[int(v['quad']),int(v['qm'])]==[qu,qm] and 'forb: []' in y
        need(ok,p+': settings')
    r=re.findall(rf'^CASE n={n} d=4 {c}: starts={st} classes=(\d+) closures=\d+ solutions=(\d+) unsure=(\d+) complete=(\w+) time=[\d.]+s cpu=([\d.]+)s$',s,re.M)
    if not r or r[-1][3]!='true' or r[-1][2]!='0' or 'panicked' in s: need(False,p+': not complete'); return None
    return int(r[-1][0]),int(r[-1][1]),float(r[-1][4])
def caseB(n,c):
    r=B(n,c,'f1')
    if r: return r
    if c=='c4':
        q=[B(n,x,'f2') for x in ('q1','v2','d1','d2','d3')]
        return tuple(map(sum,zip(*q))) if all(q) else None
    return B(n,c,'f2')
def A1(n,c):                 # one untyped case of program A
    for t in ('w21a','w25a'):
        p=f'programA/runs/{t}_{n}_{c}.log'
        if os.path.exists(p):
            s=open(p).read(); r=re.search(rf'^RESULT n={n} d=4 case={c} COMPLETE PART=0/1 LOOK=\d+ classes (\d+) raw \d+ nodes \d+ peak waiting \d+ graphs (\d+) time \S+s$',s.strip().split('\n')[-1])
            h=re.search(rf'^n={n} d=4 f={53-n} case={c} start states (\d+) LOOK=\d+ PART=0/1 uses (\d+) of them',s,re.M); w=START[int(c[1])] if c[0]=='p' else {'m0':3}.get(c,1)
            if r and h and int(h[1])==int(h[2])==w and '\nGRAPH' not in s: return int(r[1]),int(r[2])
    return None
def At(n,c):                   # a case divided by types: every type once
    k=int(c[1]); got={}; order=None
    for p in sorted(glob.glob(f'programA/runs/w2?a_{n}_{c}t*.log')):
        s=open(p).read(); h=re.search(r'typed runs: (\d+) types from (\d+) start states, order \[([\d, ]+)\]',s); need('\nGRAPH' not in s,p)
        if not h: continue
        o=[int(x) for x in h[3].split(',')]; need(int(h[1])==TYPES[k] and int(h[2])==START[k] and sorted(o)==list(range(TYPES[k])) and order in (None,o),p+': types'); order=o
        for r in re.finditer(rf'^RESULT n={n} d=4 case={c}t\[(\d+):type(\d+)\] COMPLETE PART=0/1 LOOK=\d+ classes (\d+) raw \d+ nodes \d+ peak waiting \d+ graphs (\d+) time \S+s$',s,re.M):
            need(o[int(r[1])]==int(r[2]),p+': order'); got.setdefault(int(r[1]),(int(r[3]),int(r[4])))
    return tuple(map(sum,zip(*got.values()))) if len(got)==TYPES.get(k) else None
def Ap(n,c):                   # a case continued in parts from a saved store
    f=f'programA/runs/{n}_{c}_stage1.log'
    if not os.path.exists(f): return None
    s=open(f).read(); h=re.search(r'FIRST STAGE below \d+ edges PART=0/1 LOOK=\d+ classes (\d+) nodes \d+: (\d+) waiting states saved to \S+ check sum (\w+)',s); need(bool(h) and 'GRAPH' not in s,f)
    P=glob.glob(f'programA/runs/parts/{n}_{c}_*of*.log'); m={int(re.search(r'of(\d+)\.log',p)[1]) for p in P}; need(len(m)==1,f'{n} {c}: parts'); m=m.pop(); C=int(h[1]); G=0; U=0; seen=set()
    for i in range(m):
        if not os.path.exists(f'programA/runs/parts/{n}_{c}_{i}of{m}.log'): need(False,f'{n} {c}: part {i} is missing'); return None
        s=open(f'programA/runs/parts/{n}_{c}_{i}of{m}.log').read(); r=re.search(rf'^RESULT n={n} d=4 case={c} COMPLETE PART={i}/{m} LOOK=\d+ classes (\d+) raw \d+ nodes \d+ peak waiting \d+ graphs (\d+) time \S+s$',s,re.M)
        u=re.search(rf'case={c} start states (\d+) from \S+ check sum (\w+) LOOK=\d+ PART={i}/{m} uses (\d+) of them',s)
        if not (r and u and u[1]==h[2] and u[2]==h[3]): need(False,f'{n} {c}: part {i}'); return None
        C+=int(r[1]); G+=int(r[2]); U+=int(u[3])
    need(U==int(h[2]),f'{n} {c}: the parts use {U} of {h[2]} graphs'); return C,G
def caseA(n,c):
    if c in ('p2','p3','p4'): return At(n,c)
    r=A1(n,c)
    if r is None and c=='c4':
        q=[A1(n,x) or Ap(n,x) for x in ('c4s','m0','m1','m2','m3')]; r=tuple(map(sum,zip(*q))) if all(q) else None
    return r
T2={}; cpu=0
print('\n n   f   program A      program B      cases')
for n in range(53,41,-1):
    b={c:caseB(n,c) for c in cases(n)}; a={c:caseA(n,c) for c in cases(n)} if n<=48 else {}
    for nm,x in (('A',a),('B',b)):
        for c,v in x.items(): need(v is not None,f'program {nm}, order {n}, case {c}: not complete'); need(v is None or v[1]==0,f'program {nm}, order {n}, case {c}: graphs found')
    if any(v is None for v in list(a.values())+list(b.values())): continue
    cpu+=sum(v[2] for v in b.values()); T2[n]=(a,b); print(f'{n:2d}  {53-n:2d}  {format(sum(v[0] for v in a.values()),",d") if a else "-":>12s}  {sum(v[0] for v in b.values()):12,d}     {" ".join(b)}')
print('processor time of program B: %.1f hours'%(cpu/3600))
if 42 in T2 and 43 in T2:
    print('\ncase   43: A          43: B          42: A          42: B')
    for c in cases(42): print(f'{c:3s}  '+'  '.join(f'{T2[n][i][c][0]:13,d}' for n in (43,42) for i in (0,1)))
for c in ('c3','p6'): 
    for t in ('f1','f2'):
        r=B(41,c,t)
        if r: print(f'order 41, case {c}, star_{t}: {r[1]} graphs'); need(r[1]==dict(c3=10,p6=6)[c],'order 41 '+c)
print('\nRESULT:','EVERYTHING AS CLAIMED' if not bad else f'{len(bad)} PROBLEMS'); sys.exit(bool(bad))
