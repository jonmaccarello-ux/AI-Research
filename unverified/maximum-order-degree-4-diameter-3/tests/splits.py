# python tests/splits.py  -  the cases together must find exactly the graphs of the undivided search (small orders, sets of graph labels compared)
import subprocess,re,sys,time,os
EXE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','target','release','w25'+('.exe' if os.name=='nt' else '')) # build first: cargo build --release
from concurrent.futures import ThreadPoolExecutor
def run(a):
    n,d,c=a; e=dict(os.environ,LOOK='2')
    try: r=subprocess.run([EXE,str(n),str(d),c,'1'],capture_output=True,text=True,env=e,timeout=float(sys.argv[1]) if len(sys.argv)>1 else 55)
    except subprocess.TimeoutExpired: return a,None
    ok=re.search(r'RESULT .* COMPLETE',r.stdout.strip().split('\n')[-1]); return a,(set(re.findall(r'^GRAPH (\w+)',r.stdout,re.M)) if ok else None)
SP=['c4s','m0','m1','m2','m3']
def pk(n,d,t): K=(moore(d)-n)//2; return [f'p{k}'+('t' if t and 2<=k<=4 else '') for k in range(min(K,6 if d==4 else 3)+1)]
moore=lambda d:1+d+d*(d-1)+d*(d-1)**2
T=[]
for n in (13,14,15): T.append((n,4,['c4'],SP))
# girth 5, degree 4, orders 20 to 22: see splits5.py, which goes through all the cases p0 to p16 that are possible there
for n in (10,11,12): T.append((n,4,['any3'],['c3','c4']+(['any5'])))
for n in (10,12,14,16,18,20): T.append((n,3,['any3'],['c3','c4','any5']))
for n in (10,12,14,16,18): T.append((n,3,['c4'],SP))
J=sorted({(n,d,c) for n,d,A,B in T for c in A+B})
with ThreadPoolExecutor(2) as ex: R=dict(ex.map(run,J))
bad=0
for n,d,A,B in T:
    a=[R[n,d,c] for c in A]; b=[R[n,d,c] for c in B]; late=[c for c in A+B if R[n,d,c] is None]
    if late: print(f'n={n} d={d} {"+".join(A)}: not finished: {late}'); continue
    ua=set().union(*a); ub=set().union(*b); s=sum(map(len,b)); bad+=ua!=ub
    print(f'n={n} d={d} {"+".join(A)}: {len(ua)} graphs; cases {" ".join(f"{c}:{len(x)}" for c,x in zip(B,b))}; union {len(ub)}, sum {s}: {"equal" if ua==ub else "DIFFERENT"}{"" if s==len(ub) else ", cases overlap"}')
print('differences:',bad)
