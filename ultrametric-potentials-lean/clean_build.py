"""Run from UltrametricPotentials with lake env python3 ../clean_build.py.
Uses the installed Lean and built external dependencies. Ignores project objects."""
from pathlib import Path
import concurrent.futures as cf
import hashlib,json,os,re,subprocess,sys,tempfile
from graphlib import TopologicalSorter
root=Path.cwd()
names=json.loads(Path('lakefile.toml').read_text().split('roots = ')[1])
manifest=dict(line.split() for line in Path('../checks/compiled.txt').read_text().splitlines())
if set(manifest)!=set(names) or len(names)!=len(manifest):
    raise SystemExit('Module list differs from recorded build.')
graph={}
for name in names:
    src=Path(name+'.lean')
    if hashlib.sha256(src.read_bytes()).hexdigest()!=manifest[name]:
        raise SystemExit('Source changed: '+str(src))
    imports=set(re.findall(r'^import +([.A-Za-z0-9_]+)',src.read_text(),re.M))
    graph[name]={k for k in imports if k!='Init' and not k.startswith('Mathlib.')}
    if graph[name]-set(names):
        raise SystemExit('Unexpected dependencies for '+name)
env=os.environ.copy()
env['LEAN_ABORT_ON_PANIC']='1'
# Drop any search directory with previously built objects for project modules.
external=[s for s in env.get('LEAN_PATH','').split(os.pathsep)
          if s and not any((Path(s)/(n+'.olean')).exists() for n in names)]
def call(*cmd):
    subprocess.run(cmd,env=env,check=True)
with tempfile.TemporaryDirectory(prefix='ultrametric-') as tmp:
    env['LEAN_PATH']=os.pathsep.join([tmp]+external)
    print('Search path',env['LEAN_PATH'],flush=True)
    call('lean','--version')
    def build(name):
        call('lean','-j3','-DwarningAsError=true','-o',str(Path(tmp,name+'.olean')),name+'.lean')
        return name
    ts=TopologicalSorter(graph)
    ts.prepare()
    count=0
    active=set()
    with cf.ThreadPoolExecutor(max_workers=int(env.get('JOBS','3'))) as pool:
        while ts.is_active():
            active.update(pool.submit(build,k) for k in ts.get_ready())
            done,active=cf.wait(active,return_when=cf.FIRST_COMPLETED)
            for future in done:
                n=future.result()
                ts.done(n)
                count+=1
                print(count,n,flush=True)
    print('Completed',count,'library modules',flush=True)
    for script in ('check_supplements','check_extension','check_reports'):
        call(sys.executable,'../'+script+'.py')
