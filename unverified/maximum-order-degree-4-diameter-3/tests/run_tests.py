# python tests/run_tests.py [hidden] [recovery] [faults] [programB] [seconds=20] [jobs=4]        (no names: all four groups)
# Runs the tests of Section 7 of the paper again, on the exact source files in programA/ and programB/.
# Needs rustc; programB also needs a finished `cargo build --release`.
#   hidden    known graphs are hidden, a part of their edges is shown to the rules of program A, and no rule may discard an edge of the hidden graph
#   recovery  the complete search of program A is started from a part of a known graph and has to find that graph again
#   faults    twelve deliberate faults are put into w21.rs, one at a time; the hidden-graph test has to notice every one of them
#   programB  the same kinds of test for star_f2, which has them built in, and its complete lists of small graphs
import subprocess, sys, os, re, time
from concurrent.futures import ThreadPoolExecutor

H = os.path.dirname(os.path.abspath(__file__)); os.chdir(H); os.makedirs('build', exist_ok=True)
X = '.exe' if os.name == 'nt' else ''
GROUPS = ['hidden', 'recovery', 'faults', 'programB']
opt = dict(a.split('=', 1) for a in sys.argv[1:] if '=' in a)
names = [a for a in sys.argv[1:] if '=' not in a] or GROUPS
if set(names) - set(GROUPS) or set(opt) - {'seconds', 'jobs'}: sys.exit('usage: python tests/run_tests.py [hidden] [recovery] [faults] [programB] [seconds=20] [jobs=4]')
SEC = opt.get('seconds', '20'); JOBS = int(opt.get('jobs', '4'))
FAULTS = ['bad', 'dem13', 'f1', 'f3', 'f4', 'order', 'r7', 's2', 's3', 't1', 't2', 'two']
EXE = {}

def sh(cmd):
    r = subprocess.run(cmd, stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, universal_newlines=True)
    return r.returncode, r.stdout

def build(maker, engine, fault=''):
    b = f"build/{maker}_{engine}{'_' + fault if fault else ''}"
    c, o = sh([sys.executable, maker + '.py', f'../programA/{engine}.rs', b + '.rs'] + ([fault] if fault else [])); assert c == 0, o[-2000:]
    c, o = sh(['rustc', '-A', 'warnings', '-C', 'opt-level=3', '-C', 'target-cpu=native', '-o', b + X, b + '.rs']); assert c == 0, o[-2000:]
    return os.path.join('.', b + X)

FUZZ = r'^FUZZ graphs (\d+) states (\d+) .*violations (\d+)'

def hidden(engine, sols, seed):
    c, o = sh([EXE['mkfuzz', engine], f'graphs/{sols}.txt', SEC, '1', str(seed)]); m = re.search(FUZZ, o, re.M)
    if not m: return False, o[-300:]
    return c == 0 and m[3] == '0' and int(m[2]) > 0 and 'VIOLATION ' not in o, f'{m[1]} graphs, {m[2]} states, {m[3]} violations'

def recovery(engine, sols, seed, edges):
    c, o = sh([EXE['mkrec', engine], f'graphs/{sols}.txt', SEC, str(seed), str(edges)]); m = re.search(r'^RECOVER runs (\d+) missed (\d+)', o, re.M)
    if not m: return False, o[-300:]
    return c == 0 and m[2] == '0' and int(m[1]) > 0 and 'MISSED' not in o, f'{m[1]} searches, {m[2]} missed'

def fault(f):
    c, o = sh([build('mkfuzz', 'w21', f), 'graphs/sols3.txt', SEC, '1', '5']); m = re.search(FUZZ, o, re.M)
    if not m: return False, o[-300:]
    return int(m[3]) > 0, f'noticed: {m[3]} violations in {m[2]} states' if m[3] != '0' else f'NOT noticed in {m[2]} states'

def star(args, kind, want=None):
    c, o = sh([os.path.join('..', 'target', 'release', 'star_f2' + X)] + args.split())
    if kind == 'list':
        m = re.findall(r'^RESULT .*graphs=(\d+) .*unsure=(\d+) complete=(\w+)', o, re.M)
        return (c == 0 and m[-1] == (str(want), '0', 'true'), f'{m[-1][0]} graphs, expected {want}') if m else (False, o[-300:])
    if kind == 'plant':
        m = re.search(r'^PLANT .*searches (\d+), hidden graph found (\d+), LOST (\d+), cut by the class limit (\d+)', o, re.M)
        return (c == 0 and m[3] == '0' and int(m[2]) > 0, f'{m[1]} searches, {m[2]} found, {m[3]} lost, {m[4]} stopped at the size limit') if m else (False, o[-300:])
    m = re.search(r'^TEST5 .*?FAILURES (\d+)', o, re.M)
    if not m: return False, o[-300:]
    return (int(m[1]) == 0) if kind == 'test' else int(m[1]) > 0, f'{m[1]} failures' + (' (the fault was noticed)' if kind == 'fault' and m[1] != '0' else '')

J = []
if 'hidden' in names:
    J += [(f'hidden {e} {s}', hidden, (e, s, 11 + i)) for e in ('w21', 'w25') for i, s in enumerate(('sols2', 'sols3', 'sols4', 'sols5'))]
if 'recovery' in names:
    J += [(f'recovery {e} {s}', recovery, (e, s, k, n)) for e in ('w21', 'w25') for k, (s, n) in enumerate((('sols4', 60), ('sols5', 52)), 1)]
if 'faults' in names:
    J += [(f'fault {f}', fault, (f,)) for f in FAULTS]
if 'programB' in names:
    J += [(f'star_f2 complete list n={n} d={d}', star, (f'run {n} {d} quiet=1', 'list', g)) for n, d, g in
          ((8, 3, 5), (10, 3, 16), (12, 3, 34), (14, 3, 34), (16, 3, 14), (18, 3, 1), (20, 3, 1), (8, 4, 6), (9, 4, 16), (10, 4, 59), (11, 4, 264), (12, 4, 1528))]
    J += [(f'star_f2 hidden edges {g}', star, (f'test5 graphs/{g}.txt {SEC} {s} quiet=1', 'test')) for g, s in (('B_all', 201), ('B_large', 202))]
    J += [(f'star_f2 hidden graphs {o.split()[0]}', star, (f'plant graphs/B_large.txt {SEC} {s} mix=1 max=4000 {o}', 'plant'))
          for s, o in ((301, 'case=c3 show=780'), (302, 'case=q1 show=740'), (303, 'case=p show=720'))]
    J += [(f'star_f2 fault {f}', star, (f'test5 graphs/B_all.txt {SEC} {160 + f} quiet=1 fault={f}', 'fault')) for f in (1, 12, 13, 14, 15, 20, 22)]

need = [(m, e) for m, g in (('mkfuzz', 'hidden'), ('mkrec', 'recovery')) if g in names for e in ('w21', 'w25')]

def go(j):
    t = time.time()
    try: ok, msg = j[1](*j[2])
    except Exception as x: ok, msg = False, repr(x)[:600]
    print(f"{'pass' if ok else 'FAIL'}  {j[0]:<34} {time.time() - t:4.0f}s  {msg}", flush=True); return ok

with ThreadPoolExecutor(JOBS) as ex:
    for k, p in zip(need, ex.map(lambda k: build(*k), need)): EXE[k] = p
    r = list(ex.map(go, J))
print(f'\n{len(r)} tests, {r.count(False)} failed'); sys.exit(0 if r and all(r) else 1)
