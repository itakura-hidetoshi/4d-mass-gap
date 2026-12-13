#!/usr/bin/env python3
"""Offline audit of exact BAP R4 independent leaf and Lake log archives."""
import argparse,hashlib,json,re,zipfile
from pathlib import Path,PurePosixPath
BASE='6e45ff8769eb0a118d9628cf591ed34b04054c7e'
HEAD='e4677888dfe6fe32b05055f0b4a83d07fc74b8fd'
TEST='b4f666302c731da57d27e7af1e959929c3e99604'
TREE='19aa1515279ddb16f05bc763b1134df6784999dd'
MATH='fb367457119f753c865fae18eacb9503012f0170'
BLOB='96095f5107fa781c24e2dff94451d719130a2e37'
SOURCE='8b9d889dc06f7134a313cb289a123098c7a516127b6ce1e902cd1c9e009fd749'
LEAF='MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonRandomScanEntropyConvexityV5_PZ37BAP.lean'
NAMES={'MGAP4D.MathlibAnalytic.p4Q2PZ37BAP_'+n for n in ('logsum','average_cont','average_lower','entropy_logratio','entropy_average','block_average','integrated_average','scan_preservation','scan_invariance','scan_contraction')}
AX={n:['Classical.choice','Quot.sound','propext'] for n in sorted(NAMES)}
def sha(b): return hashlib.sha256(b).hexdigest()
def blob(b): return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def archive(path,size,digest):
    b=path.read_bytes(); assert len(b)==size and sha(b)==digest
    z=zipfile.ZipFile(path); ns=z.namelist()
    assert z.testzip() is None and len(ns)==len(set(ns))
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts and not n.endswith('/') and '\\' not in n for n in ns)
    return z
def audit(delta,log,sandbox):
    with archive(delta,572841,'664331a9d4bc77366ecacb9b70d8a9b240f7910e32812e88af945e80b0a5437a') as d, archive(log,218425,'c8978f655f1801d956700922882287db77210fb180752230446f4b51311aa2c9') as l, archive(sandbox,403710,'61fe2fdebb61c0005ac4823a989ac14d1e2b74ccc759624b0027ed32b4dfccd8') as s:
        raw=d.read('receipt.json'); r=json.loads(raw)
        assert r['schema']==r['attempt']==1 and r['repository']=='itakura-hidetoshi/4d-mass-gap' and r['pr']==7771 and r['run_id']==49076708918
        assert (r['base'],r['head'],r['test_merge'])==(BASE,HEAD,TEST)
        assert r['binding']['tree']==TREE and r['binding']['math_tree']==MATH
        assert r['binding']['pins']=={'lake-manifest.json':'01260678b674ab241e753563e913c7ce9c6ba659','lakefile.lean':'22126bb16f47cf92042d6166dd7b0daddd2ca1b3','lean-toolchain':'6c7e31fffe3e03be3e0d7021acd9cd848e44db26'} and r['binding']['root_lean']=='036b534e283b84ef3d9ffb6d45f311213f5b4ecf'
        assert r['leaves']==[LEAF] and r['audit']==AX
        assert len(r['files'])==8 and set(d.namelist())=={'receipt.json'}|{'delta/'+x['path'] for x in r['files']}
        for x in r['files']:
            b=d.read('delta/'+x['path']); assert len(b)==x['size'] and sha(b)==x['sha256'],x['path']
        o=[x for x in r['files'] if x['path'].endswith('.olean')]; assert len(o)==1 and o[0]['size']==978152 and o[0]['sha256']=='4f418ec0c91303d465d04da6e2c9b0c36181755807bdbc393a9c834013aef38e'
        assert l.namelist()==['lean-fast.log']; lograw=l.read('lean-fast.log'); assert sha(lograw)=='e875f0b4bee0b3ce0fe52e95cd496d89495633daa9c2e21326ba5c9482639d05'
        text=re.sub(r'\x1b\[[0-9;]*m','',lograw.decode()); lines=text.splitlines(); target=[x for x in lines if LEAF+':' in x]; parsed=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",'\n'.join(target)); ax={n:sorted(v.strip() for v in a.split(',')) for n,a in parsed}
        assert len(parsed)==10 and ax==AX and not any(re.search(r'warning:|error:|sorryAx',x) for x in target) and 'Build completed successfully (11910 jobs).' in text
        source=s.read('GREEN/BAP.lean'); assert blob(source)==BLOB and sha(source)==SOURCE and len(source.decode().splitlines())==261
        sg=json.loads(s.read('GREEN/receipt.json')); assert sg['sha256']==SOURCE and sg['blob']==BLOB and sg['mcp_gate']==sg['direct_gate']=='SUCCESS'
        for k in ('full_source_evaluation','direct_full_source_evaluation'):
            v=sg[k]; assert v['complete'] and v['terminal'] and not v['all_diagnostics'] and {row['name']:row['axioms'] for row in v['rows']}==ax
        return dict(status='VERIFIED_SAVED_BAP_R4_INDEPENDENT_EVIDENCE',pr=7771,run_id=49076708918,base=BASE,head=HEAD,test_merge=TEST,tree=TREE,math_tree=MATH,source_blob=BLOB,source_sha256=SOURCE,receipt_sha256=sha(raw),raw_log_sha256=sha(lograw),log_lines=len(lines),leaf_files=len(r['files']),olean_bytes=o[0]['size'],olean_sha256=o[0]['sha256'],axioms=ax,errors=0,warnings=0,sorryAx=0,sandbox_and_independent_axioms_equal=True,live_lean_reexecuted=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--delta',type=Path,required=True);p.add_argument('--log',type=Path,required=True);p.add_argument('--sandbox',type=Path,required=True);a=p.parse_args();print(json.dumps(audit(a.delta,a.log,a.sandbox),sort_keys=True))
