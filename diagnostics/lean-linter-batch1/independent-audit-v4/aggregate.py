import pathlib,json,hashlib,sys,zipfile,subprocess,os,gc
D=pathlib.Path(__file__).parent
P=json.loads((D/'pins.json').read_text()); R=pathlib.Path(sys.argv[1]); R.mkdir(parents=True,exist_ok=True)
def require(b,m):
    if not b: raise RuntimeError(m)
def hs(f):
    h=hashlib.sha256()
    for x in iter(lambda:f.read(1048576),b''): h.update(x)
    return h.hexdigest()
def sha(p):
    with p.open('rb') as f:return hs(f)
mods=[x[:-5].replace('/','.') for x in P['files']]
allnames=set(); allmods=[]; reports=[]; theorem_count=0
def consume(rows,expected):
    global theorem_count
    names={x['name'] for x in rows}
    require(len(rows)>0 and len(names)==len(rows) and not(names & allnames),'duplicate declaration')
    require(set(x['module'] for x in rows)==set(expected),'module coverage mismatch')
    require(all(x['kind']!='axiom' and set(x['axioms'])<={'Classical.choice','Quot.sound','propext'} for x in rows),'forbidden axiom')
    allnames.update(names); allmods.extend(expected); theorem_count+=sum(x['kind']=='theorem' for x in rows)
def roots(c):
    return c['base']==P['base'] and c['candidate']==P['candidate'] and c['base_tree']==P['base_tree'] and c['candidate_tree']==P['candidate_tree']
for g in P['r3']['groups']:
    path=R/('r3-'+g['id']+'.zip')
    result=subprocess.run(['curl','--fail','--silent','--show-error','--location','-H','Authorization: Bearer '+os.environ['GH_TOKEN'],'-H','Accept: application/vnd.github+json',os.environ['GITHUB_API_URL']+'/repos/'+os.environ['GITHUB_REPOSITORY']+'/actions/artifacts/'+str(g['artifact'])+'/zip','-o',str(path)])
    require(result.returncode==0,'R3 artifact download failed')
    require(path.stat().st_size==g['bytes'] and sha(path)==g['sha256'],'R3 artifact digest mismatch')
    with zipfile.ZipFile(path) as z:
        require(z.testzip() is None and len(z.namelist())==g['files']==len(set(z.namelist())),'R3 CRC/file set mismatch')
        require(hashlib.sha256(z.read('pins.json')).hexdigest()==P['r3']['pins_sha256'],'R3 pins mismatch')
        if 'failure' in g:
            require('comparison.json' not in z.namelist(),'R3 failure evidence mismatch')
            for x in g['completed_base']:
                require(hashlib.sha256(z.read(x['file'])).hexdigest()==x['sha256'],'R3 partial baseline digest mismatch')
            reports.append({'r3_failure':g['id'],'artifact':g['artifact'],'sha256':g['sha256'],'retained_not_certified':True})
        else:
            c=json.loads(z.read('comparison.json'))
            require(hashlib.sha256(z.read('comparison.json')).hexdigest()==g['receipt'] and roots(c) and c['success'] is True and c['group']==g['id'] and c['runner_run']==str(P['r3']['run']),'R3 receipt mismatch')
            for n,k in [('base-inventory.json','inventory'),('candidate-inventory.json','inventory'),('candidate-build.log','build_log')]:
                with z.open(n) as f:require(hs(f)==g[k],'R3 contained hash mismatch')
            rows=json.loads(z.read('base-inventory.json')); expected=mods[g['first']:g['end']]
            require(c['modules']==expected and c['base_declarations']==c['candidate_declarations']==len(rows)==g['declarations'],'R3 declaration count mismatch')
            consume(rows,expected)
            reports.append({'r3_success':g['id'],'artifact':g['artifact'],'receipt':g['receipt'],'declarations':len(rows)})
            del rows;gc.collect()
    path.unlink()
require(len(allmods)==20 and len(allnames)==247 and theorem_count==190,'R3 coverage mismatch')
for i in P['pending']:
    d=R/('linter-batch1-r4-terminal-'+str(i))
    c=json.loads((d/'comparison.json').read_text())
    require(roots(c) and c['success'] is True and c['index']==i and c['module']==mods[i] and c['type_method']=='Lean.Expr.equal' and c['runner_run']==os.environ['GITHUB_RUN_ID'],'R4 receipt mismatch')
    require((d/'pins.json').read_bytes()==(D/'pins.json').read_bytes(),'R4 pins mismatch')
    for f,h in c['files'].items():require(sha(d/f)==h,'R4 file digest mismatch')
    a=json.loads((d/'base-inventory.json').read_text());b=json.loads((d/'candidate-inventory.json').read_text());t=json.loads((d/'exact-type-comparison.json').read_text())
    require(a==b and len(a)==c['declarations']==t['count'] and t['success'] is True and sorted(t['names'])==sorted(x['name'] for x in a),'R4 exact comparison mismatch')
    consume(a,[mods[i]])
    reports.append({'r4_index':i,'module':mods[i],'declarations':len(a),'receipt_sha256':sha(d/'comparison.json')})
require(allmods==mods and len(allmods)==24,'full coverage mismatch')
report={'schema':'LEAN_LINTER_BATCH1_R4_AGGREGATE','base':P['base'],'candidate':P['candidate'],'candidate_tree':P['candidate_tree'],'maintenance_pr':P['maintenance_pr'],'r3_run':P['r3']['run'],'r4_run':os.environ['GITHUB_RUN_ID'],'modules':len(allmods),'declarations':len(allnames),'theorems':theorem_count,'groups':reports,'success':True}
(R/'aggregate.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report,indent=2))
