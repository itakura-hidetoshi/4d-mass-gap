#!/usr/bin/env python3
"""Offline audit of exact BAO R2 independent leaf and Lake log archives."""
import argparse,hashlib,json,re,zipfile
from pathlib import Path,PurePosixPath
BASE='b4a4781278184126bd5496471321ed64f36cae82'
HEAD='c81e6fef48a527cba094b79d47ccdbb273128cc9'
TEST='bc6335d413849e35a34de703525b8da58b3c7c61'
TREE='152f868dbbe6490c03ba7a65d24e51d8f36b6fef'
MATH='604e4f284a155cc9cc9078aaa44f11c6576fd94c'
BLOB='e116d83727680d7511b1f5520c0795919cc6386a'
SOURCE='81e431c9ab6f5d6ac4df1bcd05b29f76ae25ac97424e162aad8cff6961a53d1b'
LEAF='MGAP4D/MathlibAnalytic/PhysicalYangMillsWilsonSU2OriginalGenuineWilsonVolumeUniformEntropyPropagationBudgetV5_PZ37BAO.lean'
NAMES={'MGAP4D.MathlibAnalytic.p4Q2PZ37BAO_'+n for n in ('epsilon_cap','incoming_entry','outgoing_entry','incoming_budget','outgoing_budget','uniform_absorption')}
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
    with archive(delta,640569,'c5270f7ff07d08bf47e7ff00c5d57f463bddfcb0b4c3786913785cb5389efb43') as d, archive(log,218038,'c2402ac4e9c34dd3013aa67c74bef363fd97650b4ba302707d58f4e6f415ac88') as l, archive(sandbox,459915,'b1e0daf4c6a179ac114fc4d9ead688a2ab34250070749540788be2168cc81c9d') as s:
        raw=d.read('receipt.json'); r=json.loads(raw)
        assert r['schema']==r['attempt']==1 and r['repository']=='itakura-hidetoshi/4d-mass-gap' and r['pr']==7766 and r['run_id']==49068050579
        assert (r['base'],r['head'],r['test_merge'])==(BASE,HEAD,TEST)
        assert r['binding']['tree']==TREE and r['binding']['math_tree']==MATH
        assert r['binding']['pins']=={'lake-manifest.json':'01260678b674ab241e753563e913c7ce9c6ba659','lakefile.lean':'22126bb16f47cf92042d6166dd7b0daddd2ca1b3','lean-toolchain':'6c7e31fffe3e03be3e0d7021acd9cd848e44db26'} and r['binding']['root_lean']=='036b534e283b84ef3d9ffb6d45f311213f5b4ecf'
        assert r['leaves']==[LEAF] and r['audit']==AX
        assert len(r['files'])==8 and set(d.namelist())=={'receipt.json'}|{'delta/'+x['path'] for x in r['files']}
        for x in r['files']:
            b=d.read('delta/'+x['path']); assert len(b)==x['size'] and sha(b)==x['sha256'],x['path']
        o=[x for x in r['files'] if x['path'].endswith('.olean')]; assert len(o)==1 and o[0]['size']==1181432 and o[0]['sha256']=='425f56e8022bfcd834f288f74972c2fec5eed7743481bf2a12593100544b2965'
        assert l.namelist()==['lean-fast.log']; lograw=l.read('lean-fast.log'); assert sha(lograw)=='5ec2d92298ac31d1e01d4157200b477b61f84eedb7250e6b65306e68a0d11312'
        text=re.sub(r'\x1b\[[0-9;]*m','',lograw.decode()); lines=text.splitlines(); target=[x for x in lines if LEAF+':' in x]; parsed=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",'\n'.join(target)); ax={n:sorted(v.strip() for v in a.split(',')) for n,a in parsed}
        assert len(parsed)==6 and ax==AX and not any(re.search(r'warning:|error:|sorryAx',x) for x in target) and 'Build completed successfully (11909 jobs).' in text
        source=s.read('GREEN/BAO.lean'); assert blob(source)==BLOB and sha(source)==SOURCE and len(source.decode().splitlines())==178
        sg=json.loads(s.read('GREEN/receipt.json')); assert sg['sha256']==SOURCE and sg['blob']==BLOB and sg['mcp_gate']==sg['direct_gate']=='SUCCESS'
        for k in ('full_source_evaluation','direct_full_source_evaluation'):
            v=sg[k]; assert v['complete'] and v['terminal'] and not v['all_diagnostics'] and {row['name']:row['axioms'] for row in v['rows']}==ax
        return dict(status='VERIFIED_SAVED_BAO_R2_INDEPENDENT_EVIDENCE',pr=7766,run_id=49068050579,base=BASE,head=HEAD,test_merge=TEST,tree=TREE,math_tree=MATH,source_blob=BLOB,source_sha256=SOURCE,receipt_sha256=sha(raw),raw_log_sha256=sha(lograw),log_lines=len(lines),leaf_files=len(r['files']),olean_bytes=o[0]['size'],olean_sha256=o[0]['sha256'],axioms=ax,errors=0,warnings=0,sorryAx=0,sandbox_and_independent_axioms_equal=True,live_lean_reexecuted=False)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--delta',type=Path,required=True);p.add_argument('--log',type=Path,required=True);p.add_argument('--sandbox',type=Path,required=True);a=p.parse_args();print(json.dumps(audit(a.delta,a.log,a.sandbox),sort_keys=True))
