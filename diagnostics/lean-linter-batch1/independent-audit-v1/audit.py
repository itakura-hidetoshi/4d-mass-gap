import json, os, pathlib, subprocess, sys, hashlib, re
from collections import Counter
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text())
O=pathlib.Path(os.environ['AUDIT_DIR'])
O.mkdir(parents=True,exist_ok=True)
def run(*args): return subprocess.check_output(args,text=True).strip()
def require(b,msg):
    if not b: raise RuntimeError(msg)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
mode=sys.argv[1]
if mode in ('base','candidate'):
    root=P[mode]
    require(run('git','rev-parse','HEAD')==root,'wrong checkout')
    require(run('git','rev-parse','HEAD^{tree}')==P[mode+'_tree'],'wrong tree')
    require(run('git','-C','.lake/packages/mathlib','rev-parse','HEAD')==P['mathlib'],'wrong mathlib')
    require(P['lean'] in pathlib.Path('lean-toolchain').read_text(),'wrong Lean pin')
    modules=[f[:-5].replace('/','.') for f in P['files']]
    require(len(modules)==24 and len(set(modules))==24,'wrong modules')
    src='import Lean\n'+''.join('import '+m+'\n' for m in modules)
    src+='\nopen Lean Elab Command\nset_option maxHeartbeats 0\nset_option maxRecDepth 10000\n'
    src+='def batchModules : List Name := ['+', '.join('`'+m for m in modules)+']\n'
    src+=r'''
run_cmd do
  let env ← getEnv
  let mids := batchModules.filterMap env.getModuleIdx?
  unless mids.length == batchModules.length do
    throwError "Missing audited module"
  let cs := env.constants.fold (fun acc n c =>
    if !n.isInternal && !Lean.isPrivateName n &&
      (env.getModuleIdxFor? n).any (fun i => mids.contains i)
    then acc.push c else acc) (#[] : Array ConstantInfo)
  let cs := cs.qsort (fun a b => Name.lt a.name b.name)
  let mut rows : Array Json := #[]
  for c in cs do
    let axioms ← collectAxioms c.name
    let kind : String := match c with
      | .axiomInfo _ => "axiom"
      | .defnInfo _ => "def"
      | .thmInfo _ => "theorem"
      | .opaqueInfo _ => "opaque"
      | .quotInfo _ => "quot"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "ctor"
      | .recInfo _ => "rec"
    rows := rows.push (Json.mkObj [
      ("name", toJson c.name.toString), ("kind", toJson kind),
      ("levels", toJson (c.levelParams.map Name.toString)),
      ("type", toJson (reprStr c.type)),
      ("axioms", toJson ((axioms.qsort Name.lt).map Name.toString))])
  let some path ← liftIO (IO.getEnv "AUDIT_OUT") | throwError "AUDIT_OUT missing"
  liftIO (IO.FS.writeFile path (Json.compress (toJson rows)))
'''
    (O/'Audit.lean').write_text(src)
    if mode=='base':
        require(run('git','diff','--name-only',P['base'],P['candidate']).splitlines()==P['files'],'candidate file set mismatch')
        (O/'exact-source.patch').write_text(run('git','diff','--binary',P['base'],P['candidate'])+'\n')
    env=dict(os.environ,AUDIT_OUT=str(O/(mode+'-inventory.json')))
    with (O/(mode+'-audit.log')).open('w') as out:
        subprocess.run(['lake','env','lean',str(O/'Audit.lean')],env=env,stdout=out,stderr=subprocess.STDOUT,check=True)
    rows=json.loads((O/(mode+'-inventory.json')).read_text())
    require(len(rows)>24 and len({x['name'] for x in rows})==len(rows),'empty or duplicate declarations')
    print(mode, 'public declaration count',len(rows),'theorems',sum(x['kind']=='theorem' for x in rows))
elif mode=='compare':
    a=json.loads((O/'base-inventory.json').read_text())
    b=json.loads((O/'candidate-inventory.json').read_text())
    allowed={'Classical.choice','Quot.sound','propext'}
    old={x['name']:x for x in a}; new={x['name']:x for x in b}
    changed=[n for n in sorted(old.keys() & new.keys()) if old[n]!=new[n]]
    forbidden=[{'name':x['name'],'axioms':x['axioms']} for x in b if not set(x['axioms'])<=allowed]
    report={'base':P['base'],'candidate':P['candidate'],'base_tree':P['base_tree'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'original_ci':P['maintenance_ci'],'runner_run':os.environ.get('GITHUB_RUN_ID'),'base_declarations':len(a),'candidate_declarations':len(b),'theorems':sum(x['kind']=='theorem' for x in b),'added':sorted(new.keys()-old.keys()),'removed':sorted(old.keys()-new.keys()),'changed_inventory':changed,'forbidden_axioms':forbidden,'base_inventory_sha256':sha(O/'base-inventory.json'),'candidate_inventory_sha256':sha(O/'candidate-inventory.json'),'candidate_build_log_sha256':sha(O/'candidate-build.log')}
    report['success']=not any(report[k] for k in ('added','removed','changed_inventory','forbidden_axioms'))
    (O/'comparison.json').write_text(json.dumps(report,ensure_ascii=False,indent=2)+'\n')
    print(json.dumps(report,ensure_ascii=False,indent=2))
    require(report['success'],'declaration or axiom comparison failed')
else: raise RuntimeError('unknown mode')
