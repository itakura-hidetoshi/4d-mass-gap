#!/usr/bin/env python3
"""Offline byte audit of the exact BAN R3 certification archives.
This checks saved evidence, not a fresh Lean run or current GitHub state.
"""
import argparse, hashlib, json, re, zipfile
from pathlib import Path, PurePosixPath

BASE='6e0834e6b491063290c9e63439928b30fc4c941b'
HEAD='280a40367f4feb08399d3e3b922af75e26d45a7d'
TEST='168e623f6c73c6e53cee07af92cded1537f4bc6d'
MERGED='b4a4781278184126bd5496471321ed64f36cae82'
TREE='9e10fe181ae44bff63ba2df35ac1f5f38723bdea'
SOURCE='e23bc68a5f436e93b6a0b3a18acbe0df80429093b47dc9ebdb6297c61f88e67a'
BLOB='60770ff6ce98cc96fa65b379b544b90b83452d59'
PREFIX='BAN/BANR3A0/'
STANDARD=['Classical.choice','Quot.sound','propext']
NAMES={'MGAP4D.MathlibAnalytic.p4Q2PZ37BAN_'+n for n in ('local_nonneg','integrated_two_refresh','self_refresh_zero','inactive_pair','finite_sum_absorb','summed_refresh_budget')}
AX={n:STANDARD for n in sorted(NAMES)}
def require(ok,msg):
    if not ok: raise ValueError(msg)
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def archive(p,size,digest):
    b=p.read_bytes(); require(len(b)==size and sha(b)==digest,'archive bytes: '+p.name)
    z=zipfile.ZipFile(p); ns=z.namelist()
    require(z.testzip() is None and len(ns)==len(set(ns)),'archive CRC/duplicates')
    require(all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and not n.endswith('/') and '\\' not in n for n in ns),'archive paths')
    return z
def axioms(s):
    a=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
    require(len(a)==len(NAMES) and {n for n,_ in a}==NAMES,'complete BAN axiom inventory')
    return {n:sorted(x.strip() for x in v.split(',')) for n,v in a}
def audit(args):
    with archive(args.full,423544,'e02cf12ec75d21fa141a9065536fe5cbd3e8ef0c5a809499c0121f4c4eb9737e') as f, archive(args.compact,426960,'7a627ebe0c1f2b2026828be36285a8bd20f78f12838c335d1e4007fef0fe4a11') as c, archive(args.delta,607711,'ef53b67ab5e4995d781c5ab3b905388a8ff149d8eb6ecae4498ee3bdd09746bc') as d, archive(args.log,218319,'a7e4002e5d74226a06e78c16d38efd2f36fae858b4b69583bdef024d8f94aab6') as l:
        index=j(c,'full-evidence-index.json'); require(sha(c.read('full-evidence-index.json'))=='8b9939ebf7fda40dfe974b0f714de38e66dc532f53ae2f7cad4b6e509aac6079','index SHA')
        require(len(index)==68 and set(f.namelist())=={r['path'] for r in index} and len(set(f.namelist()))==68 and set(c.namelist())==set(f.namelist())|{'full-evidence-index.json'},'file inventory')
        for row in index:
            b=f.read(row['path']); require(row['included'] and len(b)==row['bytes'] and sha(b)==row['sha256'] and c.read(row['path'])==b,'byte binding: '+row['path'])
        source=f.read('GREEN/BAN.lean'); require(source==f.read(PREFIX+'Candidate.lean') and sha(source)==SOURCE and blob(source)==BLOB and len(source.decode().splitlines())==241,'source bytes')
        if args.source: require(args.source.read_bytes()==source,'canonical source bytes')
        pack=j(f,'fixed-pack.json'); require(blob(f.read('fixed-pack.json'))=='6a6050f9467c41908c65c426b12960a61139ea33','pack blob')
        require(pack['baseline_commit']==BASE and set(pack['groups'][0]['declarations'])==NAMES,'pack binding')
        require(f.read('fixed-head.txt').decode().strip()=='95cc2536abed380f4edf74144292d8cc3b7575ea','sandbox head')
        hist=dict(pack['codeai_repair']['ban_r2_failure']['historical_receipts']); hist['ban-r2-failure-replay.json']='6ec5352a8829356d791c7dd33b999acebfb63f265fcbc96e815aa1eb199d756f'
        require(len(hist)==50 and set(hist)=={n for n in f.namelist() if n.endswith('-replay.json')},'history inventory')
        for n,h in hist.items(): require(sha(f.read(n))==h,'history digest: '+n)
        require(j(f,'ban-r2-failure-replay.json')['r1_exact_audit_reexecuted'] is True,'R1 replay')
        green=j(f,'GREEN/receipt.json'); candidate=j(f,PREFIX+'receipt.json'); summary=j(f,'summary.json')
        require(sha(f.read('GREEN/receipt.json'))=='c74cfd1dc4bacf55493709b540a3587802862baf8851ee4fbbddc89faaa399be','green receipt')
        require(sha(f.read(PREFIX+'receipt.json'))=='69925186d917a4d818b8a7d0bdc713ce9396cac0cd04ea4a2c0150a84c596689','candidate receipt')
        require(green['gate_order']==['real_lean_mcp','direct_lean','output'] and green['mcp_gate']==green['direct_gate']=='SUCCESS','gate order')
        for key,file in [('full_source_evaluation','full-source-evaluation.json'),('direct_full_source_evaluation','direct-full-source-evaluation.json')]:
            v=green[key]; require(v==j(f,PREFIX+file) and v['complete'] and v['terminal'] and not v['all_diagnostics'] and v['observed_scope']==[1,241] and {r['name']:r['axioms'] for r in v['rows']}==AX,'coverage: '+key)
        raw=j(f,PREFIX+'mcp-observation-1.json')['result']; obs=raw['structuredContent']['result']; require(raw['isError'] is False and json.loads(raw['content'][0]['text'])==obs and obs['success'] and not obs['partial'] and not obs['timed_out'] and obs['still_elaborating_lines'] is None and not obs['failed_dependencies'],'raw MCP complete')
        require(all(x['severity']=='info' for x in obs['items']) and axioms('\n'.join(x['message'] for x in obs['items']))==AX,'raw MCP diagnostics and axioms')
        direct=f.read(PREFIX+'direct.log'); require(sha(direct)=='49c6c4a5bd46fe9daf970a365781dd098e24793b2cd5fb2cc33a57043f51e356' and axioms(direct.decode())==AX and not re.search(r'warning:|error:|sorryAx',direct.decode()),'raw direct')
        require(summary['records']==[green] and summary['winners']=={'BAN':SOURCE} and summary['baseline_tree_preserved'] and all(summary[k] is False for k in ('independent_ci_success','source_promoted','memory_promoted')),'sandbox summary')
        receipt=j(d,'receipt.json'); require(sha(d.read('receipt.json'))=='5e39b71c30042c52fe21c50c78828c2b28d8e036dfd421fc6ee2eb1cd2c7801a','independent receipt bytes')
        require(receipt['pr']==7763 and receipt['run_id']==49057270768 and receipt['base']==BASE and receipt['head']==HEAD and receipt['test_merge']==TEST and receipt['binding']['tree']==TREE and receipt['audit']==AX,'independent receipt binding')
        require(len(receipt['files'])==8 and set(d.namelist())=={'receipt.json'}|{'delta/'+x['path'] for x in receipt['files']},'independent files')
        for row in receipt['files']:
            b=d.read('delta/'+row['path']); require(len(b)==row['size'] and sha(b)==row['sha256'],'independent leaf: '+row['path'])
        require(l.namelist()==['lean-fast.log'],'log inventory'); log=l.read('lean-fast.log'); require(sha(log)=='3b01e5f8d057f2a8f245dc07421034eb1b1756078284888731c6dc8fc6a8643f','raw Lake log')
        s=re.sub(r'\x1b\[[0-9;]*m','',log.decode()); leaf=receipt['leaves'][0]; lines=[x for x in s.splitlines() if leaf+':' in x and 'depends on axioms:' in x]
        require(axioms('\n'.join(lines))==AX and 'Build completed successfully (11908 jobs).' in s and not re.search(r'(?:warning|error):\s*'+re.escape(leaf)+r':|'+re.escape(leaf)+r':[^\n]*:\s*(?:warning|error):',s),'independent Lake axiom/diagnostic check')
        return {'status':'VERIFIED_SAVED_BAN_SANDBOX_AND_INDEPENDENT_EVIDENCE','source_sha256':SOURCE,'full_files':68,'compact_files':69,'history_receipts':50,'independent_files':8,'axioms':AX,'errors':0,'warnings':0,'sorryAx':0,'live_lean_reexecuted':False,'live_github_reobserved':False}
if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    for n in ('full','compact','delta','log'): p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--source',type=Path); a=p.parse_args(); print(json.dumps(audit(a),sort_keys=True))
