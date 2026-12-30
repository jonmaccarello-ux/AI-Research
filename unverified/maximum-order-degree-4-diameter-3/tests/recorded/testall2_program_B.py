# python testall2.py EXE OUTDIR P [names]  - the test list for the fast engine; every test writes OUTDIR/NAME.txt, OUTDIR/SUMMARY.txt says pass or FAIL
import subprocess,sys,threading,queue,re,os,time
exe,out,P=os.path.abspath(sys.argv[1]),sys.argv[2],int(sys.argv[3]); only=sys.argv[4:]
os.makedirs(out,exist_ok=True); G='my_graphs4.txt'; H='g_hard4.txt'; J=[] # all my test graphs; H: those with 35-41 vertices
def job(name,cmds,check): 
    if not only or any(name.startswith(o) for o in only): J.append((name,cmds,check))
def run(a,t=3000):
    r=subprocess.run([exe]+a.split(),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,timeout=t,creationflags=0x4000|0x08000000); return r.stdout+('' if r.returncode==0 else 'EXIT CODE %d\n'%r.returncode)
def graphs(want): # complete lists: number of graphs, complete, nothing unsure
    def f(texts):
        got=[]
        for t in texts:
            m=re.findall(r'^RESULT .*graphs=(\d+) .*unsure=(\d+) complete=(\w+)',t,re.M); got.append(int(m[-1][0]) if m and m[-1][1:]==('0','true') else None)
        return got==want,'graphs %s expected %s'%(got,want)
    return f
def nofail(tag):
    def f(texts):
        ok=True; s=[]
        for t in texts:
            m=re.findall(r'^(%s .*)$'%tag,t,re.M); ok&=bool(m) and all('FAILURES 0 ' in x for x in m) and 'DIFFERENT' not in t; s+=[x[:260] for x in m]
        return ok,' || '.join(s)
    return f
def nodiff(tag):
    def f(texts): return all(re.search(r'^%s '%tag,t,re.M) and 'DIFFERENT' not in t and 'EXIT' not in t for t in texts),' || '.join(x[:330] for t in texts for x in re.findall(r'^%s .*$'%tag,t,re.M))
    return f
def planted(texts): # a search that stops at the class limit is no evidence: at least 80% must have finished, none may have lost its graph
    ok=True; s=[]
    for t in texts:
        m=re.search(r'^PLANT .*searches (\d+), hidden graph found (\d+), LOST (\d+), cut by the class limit (\d+), classes (\d+)',t,re.M); ok&=bool(m) and int(m[3])==0 and int(m[1])>=5 and int(m[2])*10>=8*int(m[1]); s.append(m[0][m[0].index('show'):][:190] if m else 'no result')
    return ok,' || '.join(s)
def noticed(texts): # deliberate faults: at least one failure, or a wrong number of graphs
    n=0; s=[]
    for t in texts:
        m=re.search(r'FAILURES (\d+)',t); l=re.search(r'LOST (\d+)',t); k=(int(m[1]) if m else 0)+(int(l[1]) if l else 0); n+=k; s.append(str(k))
    return n>0,'failures '+' '.join(s)
def wrong(want):
    def f(texts):
        got=[int(m) if m else -1 for t in texts for m in re.findall(r'^RESULT .*graphs=(\d+) ',t,re.M)[-1:]]; return got!=want,'graphs %s right would be %s'%(got,want)
    return f
CUB=[5,16,34,34,14,1,1]; cub=['run %d 3 quiet=1'%n for n in range(8,21,2)]; Q=[6,16,59,264]; qua=['run %d 4 quiet=1'%n for n in range(8,12)]
job('00_lists',[c for c in cub+qua+['run 12 4 quiet=1']],graphs(CUB+Q+[1528]))
for i,o in enumerate(['look=3 red=0 kb=0 k0=0 ab=1e9 wm=0','look=1 kb=1000000 k0=1000000 wm=5','look=4 lt=0.4 ab=0.5 wm=7 strict=1','look=2 nodd=1 wm=3','slow=1 look=1','look=2 eps=1 re=30 rs=5 wm=2 ws=3','look=4 ab=0.01']): job('01_lists_%d'%i,[c+' '+o for c in cub+qua],graphs(CUB+Q))
pc='case='+','.join('p%d'%k for k in range(18))
job('02_girth5',['run %d 4 quiet=1 %s'%(n,pc) for n in (19,20,21,22)],graphs([1,2,8,127])); job('02_girth5_23',['run 23 4 quiet=1 '+pc],graphs([3691])); job('02_n26_p0',['run 26 4 quiet=1 case=p0'],graphs([1]))
for s in (101,102,103,104): job('03_test5_%d'%s,['test5 %s 90 %d quiet=1'%(G,s)],nofail('TEST5'))
for c,s in (('c3',111),('v2',112),('d1',113),('d2',114),('d3',115),('q1',116)): job('03_test5_%s'%c,['test5 %s 40 %d quiet=1 case=%s'%(G,s,c)],nofail('TEST5'))
job('03_test_old',['test %s 40 105 quiet=1'%G],nofail('TEST'))
for s,o in ((121,'gmax=4'),(122,'gmin=5')): job('04_form5_%d'%s,['form5 %s 90 %d %s'%(G,s,o)],nofail('FORM5'))
job('05_cmp',['cmp %s 40 %d dd=0 %s'%(G,s,o) for s,o in ((131,'gmax=4'),(132,'gmin=5'))],nodiff('CMP')); job('05_cmp2',['cmp2 %s 40 %d dd=%d %s'%(G,s,d,o) for s,d,o in ((133,0,'gmax=4'),(134,0,'gmin=5'),(135,1,''))],nodiff('CMP2'))
job('05_cmp3',['cmp3 %s 15 %d dd=0'%(q,140+i) for i,q in enumerate(['43 c3','44 d1','45 d2','43 v2','44 d3','46 q1','45 q1','47 p3','46 p2','45 p4','46 p1','46 p0','43 p5'])],nodiff('CMP3'))
PL=[(H,'case=c3 show=780',1),(H,'case=v2 show=780',2),(H,'case=d1 show=760',3),(H,'case=d2 show=760',4),(H,'case=q1 show=740',5),(H,'case=p show=720',6),(H,'nmin=37 show=680',7),(H,'nmin=38 show=700',8),(H,'nmin=39 show=720',13),(G,'case=d3 show=700',9),(G,'nmin=29 nmax=34 show=860',10),(G,'nmin=22 nmax=28 show=930',11),(G,'nmax=16 show=150',12)]
for g,o,s in PL: job('06_plant_%02d'%s,['plant %s 60 %d mix=1 max=4000 %s'%(g,150+s,o)],planted)
job('03_test5_hard',['test5 %s 90 107 quiet=1'%H],nofail('TEST5'))
for f in (1,12,13,14,15,20,22): job('07_fault_%02d'%f,['test5 %s 25 %d quiet=1 fault=%d'%(G,160+f,f)],noticed)
for f in (16,21): job('07_fault_%02d'%f,['test5 %s 60 %d quiet=1 fault=%d'%(H,160+f,f)],noticed)
for f in (11,12,20,23): job('07_fault_%02d_form'%f,['form5 %s 25 %d fault=%d'%(G,160+f,f)],noticed)
for f in (3,6,17,18,19): job('07_fault_%02d_lists'%f,[c+' fault=%d'%f for c in cub+qua],wrong(CUB+Q))
Qu=queue.Queue(); [Qu.put(j) for j in J]; L=threading.Lock(); bad=[]
def work():
    while True:
        try: name,cmds,check=Qu.get_nowait()
        except queue.Empty: return
        t0=time.time()
        try: texts=[run(c) for c in cmds]; ok,msg=check(texts)
        except Exception as x: texts=[]; ok,msg=False,'exception %r'%x
        open('%s/%s.txt'%(out,name),'w').write('\n'.join('$ %s\n%s'%(c,t) for c,t in zip(cmds,texts)))
        with L:
            if not ok: bad.append(name)
            open(out+'/SUMMARY.txt','a').write('%s %-22s %4.0fs %s\n'%('pass' if ok else 'FAIL',name,time.time()-t0,msg))
import hashlib; open(out+'/SUMMARY.txt','a').write('# %s exe sha256 %s\n'%(time.strftime('%Y-%m-%d %H:%M:%S'),hashlib.sha256(open(exe,'rb').read()).hexdigest()))
T=[threading.Thread(target=work) for _ in range(P)]; [t.start() for t in T]; [t.join() for t in T]
open(out+'/SUMMARY.txt','a').write('# %s tests %d, failed %s\n'%(time.strftime('%H:%M:%S'),len(J),bad))
