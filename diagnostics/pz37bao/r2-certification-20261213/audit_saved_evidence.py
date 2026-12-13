import hashlib,json,re,zipfile,argparse
from pathlib import Path,PurePosixPath
BASE='b4a4781278184126bd5496471321ed64f36cae82'
HEAD='36d059406f6f189a78cee15f060c71ba8cc7138e'
SOURCE='81e431c9ab6f5d6ac4df1bcd05b29f76ae25ac97424e162aad8cff6961a53d1b'
BLOB='e116d83727680d7511b1f5520c0795919cc6386a'
PREFIX='BAO/BAOR2A0/'
STD=['Classical.choice','Quot.sound','propext']
NAMES=['MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_'+n for n in ('epsilon_cap','incoming_entry','outgoing_entry','incoming_budget','outgoing_budget','uniform_absorption')]
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def j(z,n): return json.loads(z.read(n))
def archive(p,size,digest):
    b=p.read_bytes(); assert len(b)==size and sha(b)==digest
    z=zipfile.ZipFile(p); names=z.namelist()
    assert z.testzip() is None and len(names)==len(set(names))
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and not n.endswith('/') and '\\' not in n for n in names)
    return z
def ax(s):
    rows=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",s)
    assert len(rows)==6 and [n for n,_ in rows]==NAMES
    return {n:sorted(v.strip() for v in a.split(',')) for n,a in rows}
def audit(full,compact):
    with archive(full,459915,'b1e0daf4c6a179ac114fc4d9ead688a2ab34250070749540788be2168cc81c9d') as f, archive(compact,463313,'33b0a9bb41b4b6d04e7e3229a8b4a06d2aabf021f78f6a034fed44fb498f13bd') as c:
        idx=j(c,'full-evidence-index.json'); assert sha(c.read('full-evidence-index.json'))=='804227dc73e45167c177bffb02b403f987746f40097880210c8cc99f86b9f861'
        assert len(idx)==len({r['path'] for r in idx})==68 and set(f.namelist())=={r['path'] for r in idx} and set(c.namelist())==set(f.namelist())|{'full-evidence-index.json'}
        for r in idx:
            b=f.read(r['path']); assert r['included'] and len(b)==r['bytes'] and sha(b)==r['sha256'] and c.read(r['path'])==b
        source=f.read('GREEN/BAO.lean'); assert source==f.read(PREFIX+'Candidate.lean') and sha(source)==SOURCE and blob(source)==BLOB and len(source.decode().splitlines())==178
        assert re.findall(r'(?m)^#print axioms (\S+)\s*$',source.decode())==NAMES
        pack=j(f,'fixed-pack.json'); assert blob(f.read('fixed-pack.json'))=='11ccaeada09a87644553fad076c0dbc32437589b'
        assert pack['baseline_commit']==BASE and pack['groups'][0]['declarations']==NAMES and pack['groups'][0]['candidates'][0]['blob']==BLOB
        assert f.read('fixed-head.txt').decode().strip()==HEAD
        cfg=pack['codeai_repair']; hist=dict(cfg['ban_parent']['historical_receipts']); hist['ban-parent-replay.json']='787cf5fa4aabf5bbf83e427868ffcee18d9d0a1281b8ecc7ce0ef1b72995b6c6';hist['bao-r1-failure-replay.json']='d03e69635bb2a1f8d12a8cd33d97cba39ba01746f89164e6cd5eeb3a4b8d38e6'
        assert len(hist)==52 and set(hist)=={n for n in f.namelist() if n.endswith('-replay.json')}
        for n,h in hist.items(): assert sha(f.read(n))==h,n
        parent=j(f,'ban-parent-replay.json'); assert parent['canonical']==BASE and all(parent[k] for k in ('sandbox_verified','independent_verified','publication_verified','historical_actual_archives_rechecked'))
        fail=j(f,'bao-r1-failure-replay.json');assert fail['errors']==1 and fail['warnings']==0 and fail['full_files']==63 and fail['compact_files']==64 and fail['historical_receipts_rechecked']==50 and fail['repaired_blob']==BLOB and fail['repaired_sha256']==SOURCE and fail['header_contract_preserved'] and fail['complete_terminal_real_mcp']
        g=j(f,'GREEN/receipt.json'); r=j(f,PREFIX+'receipt.json'); summ=j(f,'summary.json')
        assert sha(f.read('GREEN/receipt.json'))=='13aa759a4037d872e17c935bed03dfea9f3bcebf3e699564c4cc1b949ac7a383' and sha(f.read(PREFIX+'receipt.json'))=='998fa3204594d1cc8aec3215424d282a9d52903b337250cbefe79f93c3e9f2e9'
        assert g['gate_order']==['real_lean_mcp','direct_lean','output'] and r['gate_order']==['real_lean_mcp','direct_lean'] and g['mcp_gate']==g['direct_gate']=='SUCCESS'
        assert g['source_head']==HEAD and g['sha256']==SOURCE and g['blob']==BLOB
        A={n:STD for n in NAMES}
        for key,n in [('full_source_evaluation','full-source-evaluation.json'),('direct_full_source_evaluation','direct-full-source-evaluation.json')]:
            v=g[key]; assert v==j(f,PREFIX+n)==r[key] and v['complete'] and v['terminal'] and not v['all_diagnostics'] and v['observed_scope']==[1,178] and {x['name']:x['axioms'] for x in v['rows']}==A
        raw=j(f,PREFIX+'mcp-observation-1.json')['result']; obs=raw['structuredContent']['result']; assert raw['isError'] is False and json.loads(raw['content'][0]['text'])==obs and obs['success'] and not obs['partial'] and not obs['timed_out'] and obs['still_elaborating_lines'] is None and not obs['failed_dependencies']
        assert all(x['severity']=='info' for x in obs['items']) and ax('\n'.join(x['message'] for x in obs['items']))==A
        direct=f.read(PREFIX+'direct.log'); assert sha(direct)==g['direct_log_sha256'] and ax(direct.decode())==A and not re.search(r'warning:|error:|sorryAx',direct.decode())
        assert summ['records']==[g] and summ['winners']=={'BAO':SOURCE} and summ['head']==HEAD and summ['baseline_tree_preserved'] and all(summ[k] is False for k in ('independent_ci_success','source_promoted','memory_promoted'))
        o=f.read(PREFIX+'Candidate.olean'); assert len(o)==1188376 and sha(o)=='94779917388392591c2b901dc6cdfb15f9450241da42c8f1028240f0bc4f0879'
        return dict(status='VERIFIED_SAVED_BAO_R2_SANDBOX_EVIDENCE',canonical=BASE,sandbox_head=HEAD,source_blob=BLOB,source_sha256=SOURCE,full_files=68,compact_files=69,historical_receipts=52,axioms=A,errors=0,warnings=0,sorryAx=0,mcp_seconds=g['mcp_seconds'],direct_seconds=g['direct_seconds'],candidate_seconds=summ['elapsed_candidate_seconds'],olean_bytes=len(o),olean_sha256=sha(o),live_lean_reexecuted=False,independent_ci_success=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--full',type=Path,required=True);p.add_argument('--compact',type=Path,required=True);a=p.parse_args();print(json.dumps(audit(a.full,a.compact),sort_keys=True))
