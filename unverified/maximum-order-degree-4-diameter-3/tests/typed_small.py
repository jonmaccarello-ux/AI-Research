# python tests/typed_small.py : typed runs (forbid the types already done) against plain runs, cubic graphs of girth >= 5 and diameter <= 3 (complete list: 1,2,7,6,1,1 at orders 10..20)
import subprocess,re,os,random
EXE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','target','release','w25'+('.exe' if os.name=='nt' else '')) # build first: cargo build --release
def run(n,d,c,order=None):
    e=dict(os.environ,LOOK='2')
    if order: e['ORDER']=','.join(map(str,order))
    r=subprocess.run([EXE,str(n),str(d),c,'1'],capture_output=True,text=True,env=e,timeout=50)
    ok=re.search(r'RESULT n=\S+ d=\S+ case=\S+ COMPLETE',r.stdout.strip().split('\n')[-1]) if r.stdout.strip() else None
    t=re.search(r'typed runs: (\d+) types',r.stdout); return (set(re.findall(r'^GRAPH (\w+)',r.stdout,re.M)) if ok else None),(int(t[1]) if t else 0),r.stderr.strip().split('\n')[-1][:100]
random.seed(1); bad=0; tested=0; found=0
for n in range(10,22,2):
    K=(22-n)//2; tot=set()
    for k in range(0,K+1):
        P,_,er=run(n,3,f'p{k}'); 
        if P is None: print(n,k,'plain run failed',er); bad+=1; continue
        tot|=P
        if k<2: continue
        Q,T,er=run(n,3,f'p{k}t')
        if Q is None: print(n,k,'typed run failed',er); bad+=1; continue
        L=[Q]
        for _ in range(4):
            if T>1: o=list(range(T)); random.shuffle(o); L.append(run(n,3,f'p{k}t',o)[0])
        tested+=len(L); found+=len(P)*len(L); same=all(x==P for x in L); bad+=not same
        if P or not same: print(f'n={n} p{k}: plain {len(P)} graphs, {T} types, {len(L)} typed runs (different orders): {"all equal" if same else "DIFFERENT"}')
    A=run(n,3,'any5')[0]; bad+=A!=tot; print(f'n={n}: undivided {len(A)}, all p-cases {len(tot)} {"equal" if A==tot else "DIFFERENT"}')
print('typed runs',tested,'graphs expected in them',found,'failures',bad)
