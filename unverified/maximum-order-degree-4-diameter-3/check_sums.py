# python check_sums.py          compares every file with SHA256SUMS and reports files that are changed, missing or not listed
# python check_sums.py write    writes SHA256SUMS again (only for the authors)
import hashlib, os, sys
os.chdir(os.path.dirname(os.path.abspath(__file__))); L = 'SHA256SUMS'
SKIP = {'target', '__pycache__', '.git'}
def files():
    for d, ds, fs in os.walk('.'):
        ds[:] = sorted(x for x in ds if x not in SKIP and os.path.join(d, x).replace('\\', '/') != './tests/build')
        for f in sorted(fs):
            p = os.path.join(d, f).replace('\\', '/')[2:]
            if p != L: yield p
def sha(p):
    with open(p, 'rb') as f: return hashlib.sha256(f.read()).hexdigest()
now = {p: sha(p) for p in files()}
if sys.argv[1:] == ['write']:
    with open(L, 'w', encoding='utf-8', newline='\n') as f: f.writelines(f'{h}  {p}\n' for p, h in sorted(now.items()))
    print(len(now), 'files written to', L); sys.exit()
with open(L, encoding='utf-8') as f: want = {l[66:].rstrip('\n'): l[:64] for l in f if l.strip()}
bad = [('changed', p) for p in want if p in now and now[p] != want[p]] + [('missing', p) for p in want if p not in now] + [('not listed', p) for p in now if p not in want]
for b in bad: print(*b)
print(f'{len(want)} files listed, {len(bad)} problems'); sys.exit(1 if bad or not want else 0)
