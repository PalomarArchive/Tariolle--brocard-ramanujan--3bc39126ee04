"""Independent, local replay of the private Lean bridge. No network operations.
Usage: python replay.py OPENAI_MATH_LEAN_DIR MATHLIB_DIR [--jobs=3] [--full]
Provide lean 4.34.1 on PATH, and a standard pinned Mathlib .lake/build with its
usual dependency .olean cache. Compiles all required OAI sources into a fresh
temporary directory without touching either repository.
"""
import argparse,concurrent.futures as cf,hashlib,os,re,sys,subprocess,tempfile
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('oai',type=Path);p.add_argument('mathlib',type=Path)
p.add_argument('--jobs',type=int,default=3);p.add_argument('--full',action='store_true')
p.add_argument('--skip-sieve',action='store_true',help="Replay the large bound only.")
p.add_argument('--finite-only',action='store_true',help='Replay the independent kernel-only finite theorem.')
p.add_argument('--print-mathlib-roots',action='store_true')
arg=p.parse_args()
here=Path(__file__).absolute().parent
proof=['LowJets','HeightBridge','PrimeBook','LargeReduce','BrocardEndpoint','Conditional']
if arg.finite_only:
    if arg.full or arg.skip_sieve:p.error('Do not combine --finite-only with --full or --skip-sieve.')
    proof=[]
generated={}
if not arg.skip_sieve:
    proof.extend(['KernelSound','KernelSmall'])
    manifests={k:h for h,k in (l.split() for l in (here/'certificate-sha256.txt').read_text().splitlines())}
    with tempfile.TemporaryDirectory(prefix='brocard398-data-') as src:
        subprocess.run([sys.executable,str(here/'make_certificate.py')],cwd=src,check=True,stdout=subprocess.DEVNULL)
        for k,h in manifests.items():
            raw=(Path(src)/k).read_bytes()
            if hashlib.sha256(raw).hexdigest()!=h:raise ValueError('Certificate hash mismatch: '+k)
            generated[k]=raw
if arg.full:
    if not (here/'BrocardBound.lean').exists():raise SystemExit('Conditional checkpoint only; no full top-level attachment in this ZIP.')
    proof.append('BrocardBound')
    if not arg.skip_sieve:proof.extend(['Erdos398Pure','Erdos398Statement'])
pins={path:oid for oid,path in (line.split() for line in (here/'oai-blobs.txt').read_text().splitlines())}
def gitblob(data):return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
ml=arg.mathlib.resolve()
files={}
dep={}; math=set()
def discover(module):
    if module in dep:return
    if module.startswith('Mathlib.'):math.add(module);return
    if not module.startswith(('OAI.','BrocardKernel.')) and module not in proof:return
    rel=module.replace('.','/')+'.lean'
    src=arg.oai.resolve()/rel if module.startswith('OAI.') else here/rel
    data=generated[rel] if module.startswith('BrocardKernel.') else src.read_bytes()
    if module.startswith('OAI.') and gitblob(data)!=pins.get(rel):raise ValueError('Unexpected source: '+rel)
    files[rel]=data
    dep[module]=re.findall(r'^(?:(?:public|private|meta) )*import (?:all )?([A-Za-z0-9._]+)',data.decode(),re.M)
    for name in dep[module]:discover(name)
for name in proof:discover(name)
if arg.print_mathlib_roots:
    print(*sorted(math),sep='\n');raise SystemExit()
v=subprocess.check_output(['lean','--version'],text=True);print(v,flush=True)
if '4.34.1' not in v or '5045d0056413266e57c625dcd7c365b10e377c52' not in v:raise SystemExit('Lean pin mismatch')
print(f"Pinned sources: {len(dep)-len(proof)-len(generated)} OAI modules, {len(math)} Mathlib roots",flush=True)
with tempfile.TemporaryDirectory(prefix='brocard398-') as tmp:
    root=Path(tmp)
    for path,data in files.items():
        dest=root/path;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(data)
    env=os.environ.copy()
    libs=[root]+[p/'.lake/build/lib/lean' for p in [ml]+sorted((ml/'.lake/packages').iterdir())]
    env['LEAN_PATH']=os.pathsep.join(map(str,libs))
    def build(m):
        fn=m.replace('.','/')
        x=subprocess.run(['lean','-j2','-s65536','-DautoImplicit=false','-o',fn+'.olean',fn+'.lean'],
             cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
        if x.returncode or 'sorryAx' in x.stdout or '_native.native_decide' in x.stdout:
            print(m,x.stdout,flush=True);raise RuntimeError('Lean failure: '+m)
        if m in proof or m=='BrocardKernel.Certificate':print(x.stdout,flush=True)
    with cf.ThreadPoolExecutor(arg.jobs) as pool:
        done=set(); waiting={}
        while len(done)<len(dep):
            for m in dep:
                if m not in waiting and m not in done and all(i not in dep or i in done for i in dep[m]):
                    waiting[m]=pool.submit(build,m)
            if not waiting:raise ValueError('Cyclic import?')
            for future in cf.wait(waiting.values(),return_when=cf.FIRST_COMPLETED).done:
                m=next(m for m,f in waiting.items() if f is future)
                future.result();done.add(m);del waiting[m]
                print(f'{len(done)}/{len(dep)} OK {m}',flush=True)
print('Replay complete. Inspect the printed theorem/axiom lists and any explicit hypotheses.')

