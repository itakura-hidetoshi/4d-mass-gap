import json, os, pathlib, subprocess, sys, hashlib
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text())
O=pathlib.Path(os.environ['AUDIT_DIR'])
O.mkdir(parents=True,exist_ok=True)
def run(*args): return subprocess.check_output(args,text=True).strip()
def require(b,msg):
    if not b: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,x):
    p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+'\n')
allmodules=[f[:-5].replace('/','.') for f in P['files']]
require(len(allmodules)==24 and len(set(allmodules))==24,'wrong modules')
require([i for g in P['groups'] for i in range(g['first'],g['end'])]==list(range(24)),'invalid group partition')
group=next(g for g in P['groups'] if g['id']==os.environ['AUDIT_GROUP'])
modules=allmodules[group['first']:group['end']]
require(len(modules)>0,'empty group')
mode=sys.argv[1]
if mode in ('base','candidate'):
    root=P[mode]
    require(run('git','rev-parse','HEAD')==root,'wrong checkout')
    require(run('git','rev-parse','HEAD^{tree}')==P[mode+'_tree'],'wrong tree')
    require(run('git','-C','.lake/packages/mathlib','rev-parse','HEAD')==P['mathlib'],'wrong mathlib')
    require(P['lean'] in pathlib.Path('lean-toolchain').read_text(),'wrong Lean pin')
    if mode=='base':
        require(run('git','diff','--name-only',P['base'],P['candidate']).splitlines()==P['files'],'candidate file set mismatch')
        (O/'exact-source.patch').write_text(run('git','diff','--binary',P['base'],P['candidate'])+'\n')
    rows=[]
    shards=[]
    for k in range(0,len(modules),group['shard_size']):
        ms=modules[k:k+group['shard_size']]
        label=f'{mode}-{k//group["shard_size"]:02}'
        src=O/(label+'.lean')
        out=O/(label+'.json')
        log=O/(label+'.log')
        src.write_text('import Lean\n'+''.join('import '+m+'\n' for m in ms)
            +'\ndef batchModules : List Lean.Name := ['+', '.join('`'+m for m in ms)+']\n'
            +(D/'AuditBody.lean.txt').read_text())
        env=dict(os.environ,AUDIT_OUT=str(out))
        print('AUDIT_SHARD_START',label,ms,flush=True)
        with log.open('w') as f:
            proc=subprocess.Popen(['timeout','--kill-after=5s',str(P['shard_timeout_seconds'])+'s','/usr/bin/time','-v','lake','env','lean',str(src)],env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
            for line in proc.stdout:
                f.write(line); f.flush(); print(line,end='',flush=True)
            rc=proc.wait()
        require(rc==0,f'{label}: Lean exit {rc}')
        xs=json.loads(out.read_text())
        require(set(x['module'] for x in xs)==set(ms),f'{label}: module coverage mismatch')
        require(len(xs)>0 and len({x['name'] for x in xs})==len(xs),f'{label}: duplicate declarations')
        rows.extend(xs)
        shards.append({'label':label,'modules':ms,'declarations':len(xs),'sha256':sha(out)})
        write(O/(mode+'-progress.json'),{'shards':shards,'completed_modules':sum(len(x['modules']) for x in shards)})
        print('AUDIT_SHARD_DONE',label,len(xs),flush=True)
    require(len(rows)>0 and len({x['name'] for x in rows})==len(rows),'empty or duplicate declarations')
    require(set(x['module'] for x in rows)==set(modules),'incomplete modules')
    write(O/(mode+'-inventory.json'),sorted(rows,key=lambda x:x['name']))
    print(mode,'public declarations',len(rows),'theorems',sum(x['kind']=='theorem' for x in rows),flush=True)
elif mode=='build':
    require(run('git','rev-parse','HEAD')==P['candidate'],'wrong candidate')
    require(run('git','rev-parse','HEAD^{tree}')==P['candidate_tree'],'wrong candidate tree')
    for m in allmodules:
        p=pathlib.Path('.lake/build/lib/lean')/m.replace('.','/')
        for suffix in ('.olean','.olean.private','.olean.server','.ilean','.trace'):
            pathlib.Path(str(p)+suffix).unlink(missing_ok=True)
    with (O/'candidate-build.log').open('w') as f:
        proc=subprocess.Popen(['lake','build',*modules],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,bufsize=1)
        for line in proc.stdout:
            f.write(line); f.flush(); print(line,end='',flush=True)
        require(proc.wait()==0,'targeted independent build failed')
    for m in modules:
        p=pathlib.Path('.lake/build/lib/lean')/(m.replace('.','/')+'.olean')
        require(p.is_file() and p.stat().st_size>0,'missing independently rebuilt '+m)
    require(run('git','rev-parse','HEAD')==P['candidate'],'candidate moved')
    require(run('git','diff','--name-only')=='','tracked source changed during build')
    print('TARGETED_BUILD_DONE',len(modules),flush=True)
elif mode=='compare':
    a=json.loads((O/'base-inventory.json').read_text())
    b=json.loads((O/'candidate-inventory.json').read_text())
    allowed={'Classical.choice','Quot.sound','propext'}
    old={x['name']:x for x in a}; new={x['name']:x for x in b}
    changed=[n for n in sorted(old.keys() & new.keys()) if old[n]!=new[n]]
    forbidden=[{'name':x['name'],'axioms':x['axioms']} for x in b if not set(x['axioms'])<=allowed or x['kind']=='axiom']
    require(set(x['module'] for x in a)==set(modules) and set(x['module'] for x in b)==set(modules),'incomplete comparison coverage')
    report={'schema':P['schema'],'group':group['id'],'modules':modules,'job':os.environ.get('GITHUB_JOB'),'base':P['base'],'candidate':P['candidate'],'base_tree':P['base_tree'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'original_ci':P['maintenance_ci'],'runner_run':os.environ.get('GITHUB_RUN_ID'),'base_declarations':len(a),'candidate_declarations':len(b),'theorems':sum(x['kind']=='theorem' for x in b),'added':sorted(new.keys()-old.keys()),'removed':sorted(old.keys()-new.keys()),'changed_inventory':changed,'forbidden_axioms':forbidden,'base_inventory_sha256':sha(O/'base-inventory.json'),'candidate_inventory_sha256':sha(O/'candidate-inventory.json'),'candidate_build_log_sha256':sha(O/'candidate-build.log'),'module_count':len(modules),'scope':P['scope']}
    report['success']=not any(report[k] for k in ('added','removed','changed_inventory','forbidden_axioms'))
    write(O/'comparison.json',report)
    print(json.dumps(report,ensure_ascii=False,indent=2),flush=True)
    require(report['success'],'declaration or axiom comparison failed')
else: raise RuntimeError('unknown mode')
