# python tests/splits5.py n [seconds] : girth >= 5, degree 4: the cases p0..p_floor(f/2) (ALL of them, f = 53-n) must give exactly the graphs of the undivided search
import subprocess,re,sys,os
EXE=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','target','release','w25'+('.exe' if os.name=='nt' else '')) # build first: cargo build --release
from concurrent.futures import ThreadPoolExecutor
n=int(sys.argv[1]); T=float(sys.argv[2]) if len(sys.argv)>2 else 600; K=(53-n)//2
def run(c):
    try: r=subprocess.run([EXE,str(n),'4',c,'1'],capture_output=True,text=True,env=dict(os.environ,LOOK='2'),timeout=T)
    except subprocess.TimeoutExpired: return c,None,''
    l=r.stdout.strip().split('\n')[-1]; s=re.search(r'start states (\d+)',r.stdout)
    return c,(set(re.findall(r'^GRAPH (\w+)',r.stdout,re.M)) if re.search(r'RESULT .* COMPLETE',l) else None),f"{s[1] if s else '?'} start pictures, {l.split(' time ')[-1]}"
with ThreadPoolExecutor(3) as ex: R={c:(g,i) for c,g,i in ex.map(run,['any5']+[f'p{k}' for k in range(K,-1,-1)])}
for c,(g,i) in R.items(): print(f'n={n} {c}: {"NOT FINISHED" if g is None else len(g)} graphs; {i}')
if all(g is not None for g,_ in R.values()):
    A=R['any5'][0]; B=[R[f'p{k}'][0] for k in range(K+1)]; U=set().union(*B)
    print(f'n={n}: undivided {len(A)}, union of the cases {len(U)}, sum {sum(map(len,B))}: {"EQUAL" if A==U and len(U)==sum(map(len,B)) else "DIFFERENT"}')
else: print('n=%d: some cases not finished, no verdict'%n)
