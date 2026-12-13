#!/usr/bin/env python3
"""Offline exact-byte BAP R4 Sandbox audit; not an independent Lean execution."""
import argparse,hashlib,json,re,zipfile
from pathlib import Path,PurePosixPath
BASE='6e45ff8769eb0a118d9628cf591ed34b04054c7e'
HEAD='6d0a846f0a55f761c57b93ffad64f9cd7366589d'
SOURCE='8b9d889dc06f7134a313cb289a123098c7a516127b6ce1e902cd1c9e009fd749'
BLOB='96095f5107fa781c24e2dff94451d719130a2e37'
PREFIX='BAP/BAPR4A0/'
STD=['Classical.choice','Quot.sound','propext']
NAMES=['MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_'+n for n in ('logsum','average_cont','average_lower','entropy_logratio','entropy_average','block_average','integrated_average','scan_preservation','scan_invariance','scan_contraction')]
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def archive(p,size,digest):
    b=p.read_bytes(); assert len(b)==size and sha(b)==digest
    z=zipfile.ZipFile(p); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and not n.endswith('/') and '\\' not in n for n in ns)
    return z
def axioms(s):
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
    assert [n for n,_ in rows]==NAMES
    return {n:sorted(v.strip() for v in a.split(',')) for n,a in rows}
def audit(full,compact):
    with archive(full,403710,'61fe2fdebb61c0005ac4823a989ac14d1e2b74ccc759624b0027ed32b4dfccd8') as f, archive(compact,407354,'a56b4aaf6cf028ac128be97eeff665d5c4727a3673d92f25262c4f7742347b0c') as c:
        index=c.read('full-evidence-index.json'); assert sha(index)=='4b0ac077b2f2cf0f5d929a13d67912316a760715da17576a42d90d144214a479'
        idx=json.loads(index)
        assert len(idx)==len({r['path'] for r in idx})==73 and set(f.namelist())=={r['path'] for r in idx} and set(c.namelist())==set(f.namelist())|{'full-evidence-index.json'}
        for r in idx:
            b=f.read(r['path']); assert r['included'] and len(b)==r['bytes'] and sha(b)==r['sha256'] and c.read(r['path'])==b
        source=f.read('GREEN/BAP.lean'); assert source==f.read(PREFIX+'Candidate.lean') and sha(source)==SOURCE and blob(source)==BLOB and len(source.decode().splitlines())==261
        assert re.findall(r'(?m)^#print axioms (\S+)\s*$',source.decode())==NAMES
        pack=j(f,'fixed-pack.json'); assert blob(f.read('fixed-pack.json'))=='bbc42b6e00f1ab1fde78d808d6f3ffa15152fa83'
        assert pack['baseline_commit']==BASE and pack['baseline_mgap4d_tree']=='604e4f284a155cc9cc9078aaa44f11c6576fd94c' and pack['groups'][0]['declarations']==NAMES and pack['groups'][0]['candidates'][0]['blob']==BLOB
        assert f.read('fixed-head.txt').decode().strip()==HEAD
        cfg=pack['codeai_repair']; prior=cfg['bap_r3_warning']; hist={**cfg['bao_parent']['historical_receipts'],**prior['replayed_receipts'],'bap-r3-warning-replay.json':'702c18ae2ded82b1773d7fe81f69369a8fe58766cbdca4c9ae7adb62630edb89'}
        assert len(hist)==58 and {n for n in hist if n.endswith('-replay.json')}=={n for n in f.namelist() if n.endswith('-replay.json')}
        for n,h in hist.items(): assert sha(f.read(n))==h,n
        assert sum(n.endswith('-replay.json') for n in hist)==56
        parent=j(f,'bao-parent-replay.json'); assert parent['canonical']==BASE and all(parent[k] for k in ('sandbox_verified','independent_verified','publication_verified','historical_actual_archives_rechecked'))
        assert j(f,'bap-r1-failure-replay.json')['errors']==20 and j(f,'bap-r2-infrastructure-replay.json')['proof_observed'] is False
        fail=j(f,'bap-r3-warning-replay.json'); assert fail['errors']==0 and fail['warnings']==2 and fail['full_files']==68 and fail['compact_files']==69 and fail['historical_receipts_rechecked']==55 and fail['repaired_blob']==BLOB and fail['repaired_sha256']==SOURCE and fail['header_contract_preserved'] and fail['complete_terminal_real_mcp']
        A={n:STD for n in NAMES}; assert fail['protected_axioms']==prior['protected_axioms']==A
        g=j(f,'GREEN/receipt.json'); r=j(f,PREFIX+'receipt.json'); summ=j(f,'summary.json')
        assert sha(f.read('GREEN/receipt.json'))=='9e39816c50ddf9e4565c09319ad7ef43f9bb328a3a41ec2e68c03d75f44dc8cb' and sha(f.read(PREFIX+'receipt.json'))=='656d30b12e810c53534f60d60b3c1aaae9b8d1e4638f3c449edb74c20ecd727b'
        assert g['gate_order']==['real_lean_mcp','direct_lean','output'] and r['gate_order']==['real_lean_mcp','direct_lean'] and g['mcp_gate']==g['direct_gate']=='SUCCESS'
        assert g['source_head']==HEAD and g['sha256']==SOURCE and g['blob']==BLOB and g['complete'] and g['exit_code']==0
        for key,n in [('full_source_evaluation','full-source-evaluation.json'),('direct_full_source_evaluation','direct-full-source-evaluation.json')]:
            v=g[key]; assert v==j(f,PREFIX+n)==r[key] and v['complete'] and v['terminal'] and not v['all_diagnostics'] and v['observed_scope']==[1,261] and v['accounted_declarations']==10 and {x['name']:x['axioms'] for x in v['rows']}==A
        for k in ('mcp_audit','direct_audit'):
            a=g[k]; assert a['audited_declarations']==NAMES and a['axioms']==A and a['error_count']==a['warning_count']==0 and a['sorryAx'] is False
        raw=j(f,PREFIX+'mcp-observation-1.json')['result']; obs=raw['structuredContent']['result']; assert raw['isError'] is False and json.loads(raw['content'][0]['text'])==obs and obs['success'] and not obs['partial'] and not obs['timed_out'] and obs['still_elaborating_lines'] is None and not obs['failed_dependencies']
        assert all(x['severity']=='info' for x in obs['items']) and axioms('\n'.join(x['message'] for x in obs['items']))==A
        direct=f.read(PREFIX+'direct.log'); assert sha(direct)==g['direct_log_sha256'] and axioms(direct.decode())==A and not re.search(r'warning:|error:|sorryAx',direct.decode())
        assert summ['records']==[g] and summ['winners']=={'BAP':SOURCE} and summ['head']==HEAD and summ['baseline_commit']==BASE and summ['baseline_tree_preserved'] and all(summ[k] is False for k in ('independent_ci_success','source_promoted','memory_promoted'))
        o=f.read(PREFIX+'Candidate.olean'); assert len(o)==984952 and sha(o)=='8799abcde3469883d224d821deb6fcd16e56d15c79540e2b952ba8ccb209ee9e'
        return dict(status='VERIFIED_SAVED_BAP_R4_SANDBOX_EVIDENCE',canonical=BASE,sandbox_head=HEAD,source_blob=BLOB,source_sha256=SOURCE,full_files=73,compact_files=74,historical_receipts=56,parent_byte_audit_files=2,axioms=A,errors=0,warnings=0,sorryAx=0,mcp_seconds=g['mcp_seconds'],direct_seconds=g['direct_seconds'],candidate_seconds=summ['elapsed_candidate_seconds'],olean_bytes=len(o),olean_sha256=sha(o),live_lean_reexecuted=False,independent_ci_success=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',type=Path,required=True);p.add_argument('--compact',type=Path,required=True);a=p.parse_args();print(json.dumps(audit(a.full,a.compact),sort_keys=True))
