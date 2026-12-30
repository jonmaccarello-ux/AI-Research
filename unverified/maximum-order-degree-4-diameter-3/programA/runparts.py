# python runparts.py engine.exe n case file m procs [LOOK] : run every part i/m of a saved first stage, one thread each, below-normal priority.
# Finished parts are skipped on a restart, and a part that another runner is working on is skipped too (file lock, released when that runner ends).
# Env STEP=-1 goes through the parts from the end. "python runparts.py check n case file m" verifies that all parts are complete.
import subprocess,sys,os,time,re,hashlib,msvcrt
from concurrent.futures import ThreadPoolExecutor
def head(f): t=open(f,'rb').readline().decode().split(); return int(t[3]),t[4]
def ok(log,n,case,m,i,cnt,cs):
    if not os.path.exists(log): return None
    t=open(log).read(); r=re.search(rf"RESULT n={n} d=4 case={case} COMPLETE PART={i}/{m} LOOK=\d+ classes (\d+) raw \d+ nodes (\d+) peak waiting \d+ graphs (\d+) time (\S+)s",t); s=re.search(rf"start states (\d+) from \S+ check sum (\S+) LOOK=\d+ PART={i}/{m} uses (\d+) of them",t)
    if not r or not s: return None
    assert int(s.group(1))==cnt and s.group(2)==cs,log
    return int(s.group(3)),int(r.group(1)),int(r.group(2)),int(r.group(3)),float(r.group(4))
if sys.argv[1]=='check':
    n,case,f,m=sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]); cnt,cs=head(f); R=[ok(f"runs/parts/{n}_{case}_{i}of{m}.log",n,case,m,i,cnt,cs) for i in range(m)]; D=[r for r in R if r]
    print(f"{n} {case}: {len(D)} of {m} parts complete; states used {sum(r[0] for r in D)} of {cnt}; classes {sum(r[1] for r in D)} nodes {sum(r[2] for r in D)} graphs {sum(r[3] for r in D)}; thread-seconds so far {sum(r[4] for r in D):.0f}, expected in all {sum(r[4] for r in D)/max(1,len(D))*m:.0f}"+("  ALL PARTS COMPLETE" if len(D)==m and sum(r[0] for r in D)==cnt else "")); sys.exit()
exe,n,case,f,m,pr=sys.argv[1],sys.argv[2],sys.argv[3],sys.argv[4],int(sys.argv[5]),int(sys.argv[6]); look=sys.argv[7] if len(sys.argv)>7 else '2'; cnt,cs=head(f); sha=hashlib.sha256(open(exe,'rb').read()).hexdigest()[:16]
def one(i):
    log=f"runs/parts/{n}_{case}_{i}of{m}.log"
    if ok(log,n,case,m,i,cnt,cs): return
    lk=open(log+'.lock','w')
    try: msvcrt.locking(lk.fileno(),msvcrt.LK_NBLCK,1)
    except OSError: return                       # somebody else has it
    if ok(log,n,case,m,i,cnt,cs): return
    env=dict(os.environ,FROM=f,PART=f"{i}/{m}",LOOK=look)
    with open(log,'w') as o: o.write(f"engine {exe} {sha}\n"); o.flush(); subprocess.run(['./'+exe,n,'4',case,'1','16000000'],stdout=o,stderr=subprocess.DEVNULL,env=env,creationflags=0x4000)
    r=ok(log,n,case,m,i,cnt,cs); open('runs/summary.txt','a').write(f"{time.strftime('%m-%d %H:%M:%S')} {exe} {sha} part {i}/{m} of {n} {case}: "+(f"COMPLETE classes {r[1]} graphs {r[3]} time {r[4]}s\n" if r else "NOT COMPLETE\n"))
with ThreadPoolExecutor(pr) as ex: list(ex.map(one,range(m)[::int(os.environ.get('STEP','1'))]))
