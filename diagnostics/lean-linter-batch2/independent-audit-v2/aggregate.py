import pathlib,json,hashlib,sys,os,zipfile
from compare_inventory import compare
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text()); R=pathlib.Path(sys.argv[1])
def req(b,m):
    if not b: raise RuntimeError(m)
def sha(p):
    h=hashlib.sha256()
    with p.open('rb') as f:
        for x in iter(lambda:f.read(1048576),b''): h.update(x)
    return h.hexdigest()
allnames=set(); reports=[]; theorem_count=0; changes=[]
history=R/'linter-batch2-r2-history'
for key, pin in [('r1-failure',P['prior_audit']),('r2-lean',P['maintenance_zip']),('baseline',P['baseline_zip'])]:
    archive=history/(key+'.zip')
    req(sha(archive)==pin['sha256'],'history digest mismatch '+key)
    with zipfile.ZipFile(archive) as z:
        req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())), 'history CRC/duplicate mismatch '+key)
        if key=='r1-failure':
            a=z.read('base-inventory.json'); b=z.read('candidate-inventory.json')
            req(a==b and hashlib.sha256(a).hexdigest()==pin['inventory_sha256'],'R1 historical inventory mismatch')
        else:
            req(hashlib.sha256(z.read('lean-fast.log')).hexdigest()==pin['log_sha256'],'history log mismatch '+key)
for i,f in enumerate(P['files']):
    d=R/('linter-batch2-r2-terminal-'+str(i))
    c=json.loads((d/'comparison.json').read_text())
    req(all(c[k]==P[k] for k in ['base','candidate','base_tree','candidate_tree','maintenance_pr','schema']),'root mismatch')
    m=f[:-5].replace('/','.')
    req(c['index']==i and c['module']==m and c['runner_run']==os.environ['GITHUB_RUN_ID'] and c['success'] is True and c['type_method']=='Lean.Expr.equal','receipt mismatch')
    req((d/'pins.json').read_bytes()==(D/'pins.json').read_bytes(),'pins mismatch')
    for n,h in c['files'].items(): req(sha(d/n)==h,'file digest mismatch '+n)
    a=json.loads((d/'base-inventory.json').read_text());b=json.loads((d/'candidate-inventory.json').read_text());t=json.loads((d/'exact-type-comparison.json').read_text())
    names={x['name'] for x in a}
    observed=compare(a,b,P,i)
    req(observed==c['axiom_changes']==json.loads((d/'axiom-changes.json').read_text()),'axiom-change receipt mismatch')
    req(c['literal_target_only_success']==all(x['root'] for x in observed),'literal gate mismatch')
    changes.extend(observed)
    req(len(a)==len(names)==c['declarations']==t['count'] and t['success'] is True and sorted(names)==sorted(t['names']),'inventory mismatch')
    req(not(names&allnames) and {x['module'] for x in a}=={m},'scope mismatch')
    n=sum(x['kind']=='theorem' for x in a);req(n==c['theorems'],'theorem count mismatch')
    allnames.update(names);theorem_count+=n
    reports.append({'index':i,'module':m,'declarations':len(a),'theorems':n,'receipt_sha256':sha(d/'comparison.json'),'runner_name':c.get('runner_name')})
req(len(reports)==8 and len(allnames)==101 and theorem_count==77,'coverage mismatch')
req(sum(x['root'] for x in changes)==1,'one root repair required')
report={'schema':P['schema'],'base':P['base'],'candidate':P['candidate'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'runner_run':os.environ['GITHUB_RUN_ID'],'modules':len(reports),'declarations':len(allnames),'theorems':theorem_count,'groups':reports,'axiom_changes':changes,'literal_target_only_success':all(x['root'] for x in changes),'dependency_scoped_diagnostic_success':True,'formal_merge_authorized':False,'success':True}
(R/'aggregate.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
