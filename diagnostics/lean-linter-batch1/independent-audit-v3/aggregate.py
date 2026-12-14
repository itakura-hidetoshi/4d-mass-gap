import pathlib,json,hashlib,sys
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text())
R=pathlib.Path(sys.argv[1])
def require(b,m):
    if not b: raise RuntimeError(m)
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
mods=[x[:-5].replace('/','.') for x in P['files']]
allnames=set(); reports=[]; totals=0; allmods=[]
for g in P['groups']:
    d=R/('linter-batch1-r3-terminal-'+g['id'])
    a=json.loads((d/'base-inventory.json').read_text())
    b=json.loads((d/'candidate-inventory.json').read_text())
    c=json.loads((d/'comparison.json').read_text())
    expected=mods[g['first']:g['end']]
    require(c['success'] is True and c['group']==g['id'] and c['modules']==expected,'bad group receipt')
    require(c['base']==P['base'] and c['candidate']==P['candidate'] and c['base_tree']==P['base_tree'] and c['candidate_tree']==P['candidate_tree'],'root mismatch')
    require(c['base_inventory_sha256']==sha(d/'base-inventory.json') and c['candidate_inventory_sha256']==sha(d/'candidate-inventory.json') and c['candidate_build_log_sha256']==sha(d/'candidate-build.log'),'digest mismatch')
    require((d/'pins.json').read_bytes()==(D/'pins.json').read_bytes(),'pins mismatch')
    require(a==b and len(a)>0,'inventory mismatch')
    require(set(x['module'] for x in a)==set(expected),'coverage mismatch')
    names={x['name'] for x in a}
    require(len(names)==len(a) and not(names & allnames),'duplicate declaration')
    require(all(x['kind']!='axiom' and set(x['axioms'])<={'Classical.choice','Quot.sound','propext'} for x in a),'forbidden axiom')
    require(c['base_declarations']==len(a)==c['candidate_declarations'],'count mismatch')
    allnames.update(names); allmods.extend(expected); totals+=len(a)
    reports.append({'group':g['id'],'modules':expected,'declarations':len(a),'receipt_sha256':sha(d/'comparison.json'),'base_inventory_sha256':c['base_inventory_sha256'],'candidate_inventory_sha256':c['candidate_inventory_sha256']})
require(allmods==mods and len(allnames)==totals,'global coverage mismatch')
report={'schema':'LEAN_LINTER_BATCH1_R3_AGGREGATE','base':P['base'],'candidate':P['candidate'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'modules':len(mods),'declarations':totals,'groups':reports,'success':True}
print(json.dumps(report,indent=2))
(R/'aggregate.json').write_text(json.dumps(report,indent=2)+'\n')
