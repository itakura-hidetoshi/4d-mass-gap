import hashlib,json,pathlib,sys,zipfile
from compare_inventory import req
P=json.loads((pathlib.Path(__file__).parent/'pins.json').read_text())
d=pathlib.Path(sys.argv[1])
for key,pin in [('r1-failure',P['prior_audit']),('r2-lean',P['maintenance_zip']),('baseline',P['baseline_zip'])]:
    raw=(d/(key+'.zip')).read_bytes()
    req(hashlib.sha256(raw).hexdigest()==pin['sha256'],'history digest '+key)
    with zipfile.ZipFile(d/(key+'.zip')) as z:
        req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),'history CRC '+key)
        if key=='r1-failure':
            a=z.read('base-inventory.json'); b=z.read('candidate-inventory.json')
            req(a==b and hashlib.sha256(a).hexdigest()==pin['inventory_sha256'],'R1 inventory mismatch')
            xs=json.loads(a); cfg=P['axiom_repair']
            found=[x['name'] for x in xs if cfg['forbidden'] in x['axioms']]
            req(cfg['root'] in found,'R1 failure not observed')
            req(set(found)<={cfg['root'],*cfg['source_observed_dependent_names']},'unanticipated historical dependent declaration')
            (d/'r1-observed-dependents.json').write_text(json.dumps(found,indent=2)+'\n')
        else:
            req(hashlib.sha256(z.read('lean-fast.log')).hexdigest()==pin['log_sha256'],'history log '+key)
print('Fixed R1 failure and R2/baseline Lean archives replayed')
