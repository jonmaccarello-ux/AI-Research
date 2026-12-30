# python status_indep.py [orders] : what the independent programs indep/frozen/star_f1.rs and star_f2.rs have completed. Reads only their logs in indep/prod and accepts a
# case only if the log names the frozen source and program by their real SHA-256, ends with a complete run, used the expected case, limits and number of start pictures,
# and left nothing undecided. star_f2 splits the 4-cycle case c4 into q1 (exactly one 4-cycle), v2 (two at a vertex), d1, d2, d3 (disjoint, the closest two at distance 1, 2, 3).
import re,glob,hashlib,sys,os
os.chdir(os.path.dirname(os.path.abspath(__file__))); sha=lambda f: hashlib.sha256(open(f,'rb').read()).hexdigest()
P={t:(sha(f'indep/frozen/star_{t}.rs'),sha(f'indep/frozen/star_{t}.exe')) for t in ('f1','f2') if os.path.exists(f'indep/frozen/star_{t}.rs') and os.path.exists(f'indep/frozen/star_{t}.exe')}
S,E=P['f1']
# star_f2 counts only after its complete test list has passed and I have noted that, with its two hashes, in this file
ACC='f2' in P and os.path.exists('indep/frozen/star_f2_accepted.txt') and all(h in open('indep/frozen/star_f2_accepted.txt',encoding='utf-8').read() for h in P['f2'])
START={0:1,1:1,2:4,3:13,4:40,5:123,6:363}; FIVE=('q1','v2','d1','d2','d3')
def need(n): f=53-n; return (['c3'] if f>=8 else [])+(['c4'] if f>=5 else [])+[f'p{k}' for k in range(f//2+1)]
def limits(c):   # start pictures, girth, most pentagons at a vertex, vertices of the one 4-cycle, forbidden distances of 4-cycles
    if c[0]=='p': k=int(c[1:]); return START[k],6 if k==0 else 5,k or 255,0,0
    return {'c3':(1,3,255,0,0),'c4':(1,4,255,0,0),'q1':(1,5,255,15,0),'v2':(3,4,255,0,0),'d1':(1,4,255,0,1),'d2':(1,4,255,0,2),'d3':(1,4,255,0,3)}[c]
def case(n,c,tag='f1'):
    p=f'indep/prod/{tag}_n{n}_{c}.log'
    if tag not in P or not os.path.exists(p): return None,'not started'
    t=open(p,errors='replace').read(); f=53-n; want,g,k,quad,qm=limits(c)
    a,b=re.findall(r'# source \S+ sha256=(\w+)',t),re.findall(r'# exe +\S+ sha256=(\w+)',t)
    if not a or set(a)!={P[tag][0]} or set(b)!={P[tag][1]}: return None,'other program version'
    s=re.findall(r'^settings: case (\w+) with (\d+) start graph\(s\), Cfg \{ (.*) \}$',t,re.M); val=lambda q,x: (re.search(rf'(?:^|, ){x}: (\w+)',q) or [0,None])[1]
    exp=dict(n=n,d=4,f=f,all=2**n-1,girth=g,kmax=k,slow='false',fault=0)
    if tag=='f2': exp.update(quad=quad,qm=qm)
    if not s: return None,'just started'
    if any(x!=c or int(w)!=want or any(val(q,y)!=str(z) for y,z in exp.items()) or (tag=='f2' and 'forb: []' not in q) for x,w,q in s): return None,f'settings not as expected {s[:1]}'
    r=re.findall(rf'^CASE n={n} d=4 {c}: starts={want} classes=(\d+) closures=(\d+) solutions=(\d+) unsure=(\d+) complete=(\w+) time=([\d.]+)s cpu=([\d.]+)s$',t,re.M)
    if not r or r[-1][4]!='true' or r[-1][3]!='0' or 'panicked' in t or 'SOLUTION' in t and r[-1][2]=='0': return None,'running or stopped: '+t.strip().split('\n')[-1].strip()[:110]
    return dict(classes=int(r[-1][0]),closures=int(r[-1][1]),graphs=int(r[-1][2]),cpu=float(r[-1][6]),by=tag),''
def case2(n,c):  # star_f2; its five 4-cycle cases together are the case c4
    if c!='c4': return case(n,c,'f2')
    q={x:case(n,x,'f2') for x in FIVE}
    if all(v for v,_ in q.values()): return dict(by='f2',**{k:sum(v[k] for v,_ in q.values()) for k in ('classes','closures','graphs','cpu')}),''
    return None,'not started' if all(w=='not started' for _,w in q.values()) else ' | '.join(f"{x} {'done' if v else w}" for x,(v,w) in q.items())
def both(n): return {c:(case(n,c),case2(n,c)) for c in need(n)}
def order(n):    # per case the result of star_f1 if it is complete, otherwise that of star_f2 (once accepted); if both are complete they must find the same number of graphs
    o={}
    for c,(a,b) in both(n).items():
        assert not (a[0] and b[0]) or a[0]['graphs']==b[0]['graphs'],(n,c,a,b)
        o[c]=a if a[0] else b if b[0] and ACC else (None,a[1] if a[1]!='not started' else 'complete with star_f2, which is not accepted yet' if b[0] else b[1])
    return o
if __name__=='__main__':
    for t,(x,y) in P.items(): print(f'independent program star_{t}.rs',x[:16],f'star_{t}.exe',y[:16],'' if t=='f1' or ACC else '(not accepted yet: its results are shown, but do not count)')
    for n in (int(a) for a in sys.argv[1:]) if len(sys.argv)>1 else range(48,40,-1):
        o=order(n); q=both(n); full=all(v for v,_ in o.values()); W=[(c,t,v,w) for c,ab in q.items() for t,(v,w) in zip(('f1','f2'),ab) if w!='not started']
        if not full and not W: print(f'order {n}: not started'); continue
        g=sum(v['graphs'] for v,_ in o.values() if v); print(f"order {n}: {('ALL CASES COMPLETE, '+('NO GRAPH' if g==0 else str(g)+' GRAPHS')) if full else 'not complete'}  classes {sum(v['classes'] for v,_ in o.values() if v):,}  cpu {sum(v['cpu'] for v,_ in o.values() if v)/3600:.2f} h  complete with star_f1 alone: {all(a[0] for a,_ in q.values())}, with star_f2 alone: {all(b[0] for _,b in q.values())}")
        for c in need(n):
            L=[(t,v,w) for x,t,v,w in W if x==c]
            if not L: print(f'   {c:3s} not started')
            for t,v,w in L: print(f"   {c:3s} {t} "+(f"classes {v['classes']:>12,} closures {v['closures']:>14,} graphs {v['graphs']} cpu {v['cpu']:>10,.1f} s" if v else w))
