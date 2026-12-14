import hashlib,io,json,os,pathlib,sys,zipfile
d=pathlib.Path(sys.argv[1]); p=json.load(open(os.environ['PACK'])); cfg=p['codeai_repair']; c=cfg['independent']
h=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def verified(raw,digest):
    req(h(raw)==digest,'archive digest mismatch')
    z=zipfile.ZipFile(io.BytesIO(raw))
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),'archive CRC/scope mismatch')
    return z
raw=(d/'sandbox-r3.zip').read_bytes()
req(len(raw)==c['sandbox_bytes'],'Sandbox bytes')
with verified(raw,c['sandbox_sha256']) as z:
    req(len(z.namelist())==32,'Sandbox member count')
    for n,k in [('summary.json','sandbox_summary_sha256'),('GREEN/receipt.json','sandbox_receipt_sha256'),('fixed-pack.json','sandbox_pack_sha256')]:
        req(h(z.read(n))==c[k],'Sandbox member '+n)
    s=json.loads(z.read('summary.json')); r=json.loads(z.read('GREEN/receipt.json')); oldpack=json.loads(z.read('fixed-pack.json'))
    req(s['baseline_commit']==oldpack['baseline_commit']==c['prior_root'] and s['head']==c['prior_head'] and s['baseline_tree_preserved'] and not s['independent_ci_success'],'old root binding')
    req(s['records']==[r] and r['gate_order']==['real_lean_mcp','direct_lean','output'] and r['mcp_audit']==r['direct_audit'],'Sandbox gate mismatch')
    src=pathlib.Path(p['groups'][0]['candidates'][0]['path']).read_bytes()
    req(src==z.read('GREEN/BAX.lean')==z.read('BAX/BAXR3A0/Candidate.lean') and h(src)==s['winners']['BAX'],'candidate source mismatch')
    standard={'Classical.choice','Quot.sound','propext'}
    req(set(r['mcp_audit']['axioms'])==set(p['groups'][0]['declarations']) and all(set(v)==standard for v in r['mcp_audit']['axioms'].values()) and r['mcp_audit']['error_count']==r['mcp_audit']['warning_count']==0 and not r['mcp_audit']['sorryAx'],'Sandbox axiom audit')
    for n,k,replay in [('bax-r1-obstruction.zip','r1_obstruction','bax-r1-obstruction-replay.json'),('bax-r2-obstruction.zip','r2_obstruction','bax-r2-obstruction-replay.json'),('baw-parent.zip','baseline_ci',None)]:
        b=z.read(n); pin=cfg[k]
        with verified(b,pin['zip_sha256']) as q:
            if replay:
                prefix='BAX/BAXR1A0/' if k=='r1_obstruction' else 'BAX/BAXR2A0/'
                req(q.read(prefix+'Candidate.lean')==src and h(q.read('summary.json'))==pin['summary_sha256'] and h(q.read(prefix+'receipt.json'))==pin['receipt_sha256'],'historical failure bytes')
                failure=json.loads(q.read('summary.json')); fr=failure['records'][0]
                req(failure['head']==pin['head'] and failure['baseline_commit']==c['prior_root'] and not failure['winners'] and fr['direct_called'] is False and fr['full_source_evaluation']['accounted_declarations']==0,'historical failure binding')
                rec=json.loads(z.read(replay))
                req(rec['head']==pin['head'] and rec['zip_sha256']==pin['zip_sha256'] and rec['verified'] is True,'historical replay binding')
                (d/replay).write_bytes(z.read(replay))
            else:
                b0=q.read('receipt.json'); parent=json.loads(b0)
                req(h(b0)==pin['receipt_sha256'] and parent['base']==c['prior_root'] and parent['tree']==c['prior_tree'] and parent['source_blob']=='980402ff17909032559383db5e8187459521e670','historical BAW binding')
                req(len(parent['theorem_axioms'])==7 and all(set(v)==standard for v in parent['theorem_axioms'].values()) and all(h(q.read(n))==v for n,v in parent['files'].items()),'historical BAW audit')
                (d/'baw-parent-receipt.json').write_bytes(b0)
        (d/n).write_bytes(b)
    (d/'sandbox-r3-receipt.json').write_bytes(z.read('GREEN/receipt.json'))
with verified((d/'batch2-aggregate.zip').read_bytes(),c['batch2_aggregate_sha256']) as z:
    a=json.loads(z.read('aggregate.json'))
    req(a['base']==c['prior_root'] and a['candidate']==c['batch2_candidate'] and a['candidate_tree']==cfg['baseline_tree'] and a['runner_run']==str(c['batch2_run']) and a['success'] and a['literal_target_only_success'] and a['modules']==8 and a['declarations']==101 and a['theorems']==77,'Batch2 proof root binding')
    req(len(a['axiom_changes'])==1 and a['axiom_changes'][0]['root'] and not a['axiom_changes'][0]['added'],'Batch2 axiom scope')
(d/'history-replay.json').write_text(json.dumps({'prior_root':c['prior_root'],'new_root':p['baseline_commit'],'sandbox_sha256':c['sandbox_sha256'],'batch2_sha256':c['batch2_aggregate_sha256'],'nested_archives':3,'success':True},indent=2)+'\n')
