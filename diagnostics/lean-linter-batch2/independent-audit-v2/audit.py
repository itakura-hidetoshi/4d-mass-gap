import json,os,pathlib,subprocess,sys,hashlib,shutil
from compare_inventory import compare
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text())
O=pathlib.Path(os.environ['AUDIT_DIR'])
O.mkdir(parents=True,exist_ok=True)
i=int(os.environ['AUDIT_INDEX'])
def require(b,m):
    if not b: raise RuntimeError(m)
def run(*a): return subprocess.check_output(a,text=True).strip()
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for x in iter(lambda:f.read(1048576),b''): h.update(x)
    return h.hexdigest()
def write(p,v): p.write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
def execute(args,log,env=None):
    with log.open('w') as f:
        proc=subprocess.Popen(args,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
        for line in proc.stdout:
            f.write(line); f.flush(); print(line,end='',flush=True)
        require(proc.wait()==0,'failed '+str(args))
require(i in P['pending'] and len(P['files'])==8,'wrong module')
m=P['files'][i][:-5].replace('/','.')
olean=pathlib.Path('.lake/build/lib/lean')/(m.replace('.','/')+'.olean')
mode=sys.argv[1]
require(os.environ.get('GITHUB_RUN_ID') != str(P['maintenance_ci']),'not independent run')
if mode in ('base','candidate'):
    require(run('git','rev-parse','HEAD')==P[mode] and run('git','rev-parse','HEAD^{tree}')==P[mode+'_tree'],'wrong root')
    require(run('git','-C','.lake/packages/mathlib','rev-parse','HEAD')==P['mathlib'],'wrong mathlib')
    require(P['lean'] in pathlib.Path('lean-toolchain').read_text(),'wrong toolchain')
    require(run('git','diff','--name-only',P['base'],P['candidate']).splitlines()==P['files'],'source scope mismatch')
    require(olean.is_file() and olean.stat().st_size>0,'missing olean')
    shutil.copyfile(olean,O/(mode+'.olean'))
    src=O/(mode+'-audit.lean')
    src.write_text('import Lean\nimport '+m+'\n\ndef batchModules : List Lean.Name := [`'+m+']\n'+(D/'AuditBody.lean.txt').read_text())
    out=O/(mode+'-inventory.json')
    print('AUDIT_START',mode,m,flush=True)
    execute(['timeout','--kill-after=10s',str(P['shard_timeout_seconds'])+'s','/usr/bin/time','-v','lake','env','lean',str(src)],O/(mode+'-audit.log'),dict(os.environ,AUDIT_OUT=str(out)))
    xs=json.loads(out.read_text())
    require(len(xs)>0 and len({x['name'] for x in xs})==len(xs) and set(x['module'] for x in xs)=={m},'inventory scope mismatch')
    write(out,sorted(xs,key=lambda x:x['name']))
    print('AUDIT_DONE',mode,m,len(xs),flush=True)
elif mode=='build':
    require(run('git','rev-parse','HEAD')==P['candidate'] and run('git','rev-parse','HEAD^{tree}')==P['candidate_tree'],'wrong candidate')
    for f in P['files']:
        p=pathlib.Path('.lake/build/lib/lean')/f[:-5]
        for suffix in ('.olean','.olean.private','.olean.server','.ilean','.trace'):
            pathlib.Path(str(p)+suffix).unlink(missing_ok=True)
    execute(['lake','build',m],O/'candidate-build.log')
    require(olean.is_file() and olean.stat().st_size>0,'missing independently rebuilt olean')
    require(run('git','diff','--name-only')=='','tracked source changed during build')
elif mode=='compare':
    a=json.loads((O/'base-inventory.json').read_text())
    b=json.loads((O/'candidate-inventory.json').read_text())
    changes=compare(a,b,P,i)
    write(O/'axiom-changes.json',changes)
    src=O/'TypeCompare.lean'
    shutil.copyfile(D/'TypeCompare.lean.txt',src)
    execute(['timeout','--kill-after=10s','480s','/usr/bin/time','-v','lake','env','lean',str(src)],O/'type-comparison.log')
    t=json.loads((O/'exact-type-comparison.json').read_text())
    require(t['success'] is True and t['count']==len(a) and sorted(t['names'])==sorted(x['name'] for x in a),'exact type coverage mismatch')
    report={'schema':P['schema'],'index':i,'module':m,'base':P['base'],'candidate':P['candidate'],'base_tree':P['base_tree'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'runner_run':os.environ.get('GITHUB_RUN_ID'),'runner_name':os.environ.get('RUNNER_NAME'),'runner_job':os.environ.get('GITHUB_JOB'),'declarations':len(a),'theorems':sum(x['kind']=='theorem' for x in a),'type_method':'Lean.Expr.equal','axiom_changes':changes,'literal_target_only_success':all(c['root'] for c in changes),'files':{f:sha(O/f) for f in ['base.olean','candidate.olean','base-inventory.json','candidate-inventory.json','candidate-build.log','exact-type-comparison.json','type-comparison.log','axiom-changes.json']},'success':True}
    write(O/'comparison.json',report); print(json.dumps(report,indent=2),flush=True)
else: raise RuntimeError('unknown mode')
