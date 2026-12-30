# python status.py [hash]  -  reads the logs in runs/ and checks, order by order, that every needed case is COMPLETE.
# Engines: w21a and w25a (= w21a made faster: same tests, same search tree). A typed case may be spread over several logs, type by type.
# Nothing is believed from memory: each case needs its own finished log whose last line says COMPLETE with 0 graphs; typed cases need every type.
import re,os,sys,hashlib,subprocess
TAGS=['w21a','w25a']; TG='('+'|'.join(TAGS)+')'
START={1:1,2:4,3:13,4:40,5:123} # pictures of k pentagons at the root up to isomorphism (counted independently by check/types5.py)
TYPES={2:4,3:13,4:33,5:76}      # groups of these pictures with the same invariant `sig` (one typed run per group)
def need(n):                 # f = 53-n; a triangle costs 8, a 4-cycle 5, a pentagon 2
    f=53-n; c=[f'p{k}' for k in range(f//2+1)]
    if f>=5: c=['c4']+c
    if f>=8: c=['c3']+c
    return c
SPLIT=['c4s','m0','m1','m2','m3']
def one(n,case):
    R=[one1(tag,n,case) for tag in TAGS]; good=[r for r in R if r]
    return good[0] if good else (False if False in R else None)
def one1(tag,n,case):
    p=f'runs/{tag}_{n}_{case}.log'
    if not os.path.exists(p): return None
    t=open(p).read().strip().split('\n'); last=t[-1]; assert not any(l.startswith('GRAPH') for l in t),p
    m=re.match(rf'RESULT n={n} d=4 case={case} COMPLETE PART=0/1 LOOK=(\d+) classes (\d+) raw \d+ nodes (\d+) peak waiting (\d+) graphs (\d+) time (\S+)s$',last)
    if m:
        s=re.search(rf'^n={n} d=4 f={53-n} case={case} start states (\d+) LOOK=\d+ PART=0/1 uses (\d+) of them',open(p).read(),re.M)
        want=START[int(case[1])] if case[0]=='p' and case!='p0' else {'m0':3}.get(case,1)      # c3, c4, c4s, m1, m2, m3, p0: one start picture; m0: three
        assert s and s.group(1)==s.group(2) and int(s.group(1))==want,(p,want)
        return dict(classes=int(m[2]),nodes=int(m[3]),peak=int(m[4]),graphs=int(m[5]),time=float(m[6]),log=p)
    m=re.match(rf'RESULT n={n} d=4 case={case} COMPLETE positions 0-(\d+) of 0-(\d+) LOOK=(\d+) classes (\d+) nodes (\d+) peak waiting (\d+) graphs (\d+) \(counted once per type run\) time (\S+)s$',last)
    if m:
        k=int(case[1:-1]); T=TYPES[k]; h=re.search(r'typed runs: (\d+) types from (\d+) start states, order \[([\d, ]+)\], start states per type \[([\d, ]+)\]',t[0]); o=[int(x) for x in h[3].split(',')]
        assert int(h[1])==T==int(m[1])+1==int(m[2])+1 and int(h[2])==START[k]==sum(int(x) for x in h[4].split(',')) and sorted(o)==list(range(T)),p
        r=re.findall(rf'^RESULT n={n} d=4 case={case}\[(\d+):type(\d+)\] COMPLETE PART=0/1 LOOK=\d+ classes (\d+) raw \d+ nodes (\d+) peak waiting \d+ graphs (\d+) time',open(p).read(),re.M)
        assert [(int(a),int(b)) for a,b,*_ in r]==list(enumerate(o)) and sum(int(x[2]) for x in r)==int(m[4]) and sum(int(x[4]) for x in r)==int(m[7]),p
        return dict(classes=int(m[4]),nodes=int(m[5]),peak=int(m[6]),graphs=int(m[7]),time=float(m[8]),log=p)
    return False                                                    # exists but not finished
def parts(n,case):
    d=[x for x in os.listdir('runs/parts') if re.match(rf'{n}_{case}_0of(\d+)\.log$',x)] if os.path.isdir('runs/parts') else []
    if not d: return None
    m=int(re.match(rf'{n}_{case}_0of(\d+)',d[0])[1]); b=f'runs/{n}_{case}.bin'; o=subprocess.run([sys.executable,'runparts.py','check',str(n),case,b,str(m)],capture_output=True,text=True).stdout.strip()
    if 'ALL PARTS COMPLETE' not in o: print('      ',o); return False
    s1=open(f'runs/{n}_{case}_stage1.log').read(); c1=re.search(rf'RESULT n={n} d=4 case={case} FIRST STAGE below \d+ edges PART=0/1 LOOK=\d+ classes (\d+) nodes (\d+): (\d+) waiting states saved to \S+ check sum (\w+)',s1)
    head=open(b,'rb').readline().decode().split(); assert c1 and c1[3]==head[3] and c1[4]==head[4] and 'GRAPH' not in s1
    q=re.search(r'classes (\d+) nodes (\d+) graphs (\d+); thread-seconds so far (\d+)',o); return dict(classes=int(q[1])+int(c1[1]),nodes=int(q[2])+int(c1[2]),peak=0,graphs=int(q[3]),time=float(q[4]),log=f'runs/parts/{n}_{case}_*of{m}.log')
def pieces(n,case):            # a typed case run in several pieces (TYPES=a-b), one log each: same order everywhere, every position done
    if case[0]!='p' or not case.endswith('t'): return None
    L=sorted(x for x in os.listdir('runs') if re.match(rf'{TG}_{n}_{case}(_t\d+-\d+)?\.log$',x))
    if not L: return None
    k=int(case[1:-1]); T=TYPES[k]; order=None; got={}; tot=dict(classes=0,nodes=0,peak=0,graphs=0,time=0.0,log=f'runs/w*_{n}_{case}*.log')
    for x in L:
        t=open('runs/'+x).read(); assert '\nGRAPH' not in t,x; h=re.search(r'typed runs: (\d+) types from (\d+) start states, order \[([\d, ]+)\], start states per type \[([\d, ]+)\]',t)
        if not h: continue
        o=[int(z) for z in h[3].split(',')]; assert int(h[1])==T and int(h[2])==START[k]==sum(int(z) for z in h[4].split(',')) and sorted(o)==list(range(T)) and order in (None,o),x
        order=o
        for r in re.finditer(rf'^RESULT n={n} d=4 case={case}\[(\d+):type(\d+)\] COMPLETE PART=0/1 LOOK=\d+ classes (\d+) raw \d+ nodes (\d+) peak waiting (\d+) graphs (\d+) time (\S+)s$',t,re.M):
            p=int(r[1]); assert o[p]==int(r[2]) and int(r[6])==0,(x,p)
            if p in got: continue                            # the same type finished twice: counted once
            got[p]=1; tot['classes']+=int(r[3]); tot['nodes']+=int(r[4]); tot['peak']=max(tot['peak'],int(r[5])); tot['graphs']+=int(r[6]); tot['time']+=float(r[7])
    if len(got)<T: print(f'       {n} {case}: {len(got)} of {T} types done, still open: positions',[p for p in range(T) if p not in got]); return False
    return tot
def case(n,c):
    for v in ([c,c+'t'] if c[0]=='p' else [c]):
        r=one(n,v) or parts(n,v)
        if not r: q=pieces(n,v); r=q if q is not None else r
        if r: return [(v,r)]
        if r is False: return [(v,False)]
    if c=='c4':
        l=[(v,one(n,v) or parts(n,v)) for v in SPLIT]
        if all(x[1] for x in l) or any(x[1] is not None for x in l): return l
    return [(c,one(n,c))]
for n in range(48,41,-1):   # the engine holds at most 48 vertices; orders 53 to 49 rest on w1.rs and indep/ddx.rs
    ok=True; rows=[]
    for c in need(n):
        for v,r in case(n,c): rows.append((v,r)); ok&=bool(r) and r['graphs']==0
    print(f"order {n}: {'ALL CASES COMPLETE, NO GRAPH' if ok else 'not finished'}  (needed: {', '.join(need(n))})")
    for v,r in rows: print(f"   {v:4s} "+(f"classes {r['classes']:>10,} nodes {r['nodes']:>12,} graphs {r['graphs']} time {r['time']:>9,.1f} s  {r['log']}" if r else ('running or unfinished' if r is False else 'no log')))
if 'hash' in sys.argv:
    with open('runs/HASHES.txt','w') as f:
        for a,_,b in os.walk('runs'):
            for x in sorted(b):
                if x.endswith('.log') and x.split('_')[0] in TAGS+['42','43','44'] : p=os.path.join(a,x).replace('\\','/'); f.write(f"{hashlib.sha256(open(p,'rb').read()).hexdigest()}  {p}\n")
    print('hashes written to runs/HASHES.txt')
