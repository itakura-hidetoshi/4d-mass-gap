import hashlib,json,os,pathlib,sys
d=pathlib.Path(sys.argv[1]);p=json.load(open(os.environ['PACK']));cfg=p['codeai_repair'];c=cfg['independent']
h=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
s=json.loads((d/'summary.json').read_text()); r=json.loads((d/'GREEN/receipt.json').read_text()); old=json.loads((d/'sandbox-r3-receipt.json').read_text())
req(os.environ['RUNNER_NAME']!=c['prior_runner_name'] and os.environ['GITHUB_RUN_ID']!=str(c['prior_run']),'runner independence')
req(s['baseline_commit']==p['baseline_commit'] and s['head']==os.environ['EXACT_HEAD'] and s['baseline_tree_preserved'] and s['records']==[r],'new evaluation binding')
req(r['gate_order']==old['gate_order']==['real_lean_mcp','direct_lean','output'] and r['mcp_audit']==r['direct_audit']==old['mcp_audit']==old['direct_audit'],'independent audit differs')
req(h((d/'GREEN/BAX.lean').read_bytes())==old['sha256']==s['winners']['BAX'],'independent candidate differs')
req(set(r['mcp_audit']['axioms'])==set(p['groups'][0]['declarations']) and all(set(v)=={'Classical.choice','Quot.sound','propext'} for v in r['mcp_audit']['axioms'].values()),'axiom coverage')
for k in ['full_source_evaluation','direct_full_source_evaluation']:
    a=r[k]; b=old[k]
    req(a['complete'] and a['terminal'] and not a['all_diagnostics'] and a['accounted_declarations']==7,'full coverage '+k)
    req({v['name']:v['axioms'] for v in a['rows']}=={v['name']:v['axioms'] for v in b['rows']},'full inventory '+k)
vs=json.loads((d/'actual-mcp-package-versions.json').read_text())['observed']
req(any(all(v.get(k)==x for k,x in c['required_versions'].items()) for v in vs),'resolved MCP version mismatch')
parent=json.loads((d/'baw-parent-reobservation.json').read_text());pub=json.loads((d/'publication-receipt.json').read_text());ready=json.loads((d/'mcp-import-readiness.json').read_text())
req(parent['canonical']==pub['canonical']==p['baseline_commit'] and parent['fresh_new_root_axioms'] and pub['success'] and ready['success'],'new root not certified')
receipt={'schema':'BAX_R3_INDEPENDENT_NEW_ROOT_V1','head':s['head'],'root':p['baseline_commit'],'root_tree':cfg['baseline_tree'],'prior_root':c['prior_root'],'prior_run':c['prior_run'],'run':os.environ['GITHUB_RUN_ID'],'runner':os.environ['RUNNER_NAME'],'source_sha256':old['sha256'],'publication_run':c['publication_run'],'declarations':7,'theorems':5,'definitions':2,'axioms':r['mcp_audit']['axioms'],'candidate_bytes_match':True,'independent_ci_success':True,'source_promoted':False,'olean_equality_required':False,'files':{str(x.relative_to(d)):h(x.read_bytes()) for x in sorted(d.rglob('*')) if x.is_file() and x.name!='independent-receipt.json'}}
(d/'independent-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print('BAX R3 separate runner exact-source/axiom independent comparison SUCCESS')
