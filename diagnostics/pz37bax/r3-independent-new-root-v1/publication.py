import hashlib,io,json,os,pathlib,sys,time,urllib.request,zipfile
d=pathlib.Path(sys.argv[1]); p=json.load(open(os.environ['PACK'])); c=p['codeai_repair']['independent']
api=os.environ['GITHUB_API_URL']+'/repos/'+os.environ['GITHUB_REPOSITORY']; run=c['publication_run']
def get(path,binary=False):
    q=urllib.request.Request(api+path,headers={'Authorization':'Bearer '+os.environ['GH_TOKEN'],'Accept':'application/vnd.github+json','User-Agent':'fixed-canonical-publication-gate'})
    with urllib.request.urlopen(q,timeout=120) as r: raw=r.read()
    return raw if binary else json.loads(raw)
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
# Bounded dependency wait in GitHub Actions, not a certification shortcut.
deadline=time.monotonic()+9000
while True:
    r=get('/actions/runs/'+str(run))
    req(r['head_sha']==p['baseline_commit'] and r['event']=='push' and r['path']=='.github/workflows/pr-lean-fast-check.yml','wrong publication run')
    print('publication',run,r['status'],r.get('conclusion'),flush=True)
    if r['status']=='completed': break
    req(time.monotonic()<deadline,'HOLD_PUBLICATION_PENDING');time.sleep(60)
req(r['conclusion']=='success','publication failure')
jobs=get('/actions/runs/'+str(run)+'/jobs?per_page=100')['jobs']
checks=[j for j in jobs if j['name']=='Changed Lean fast check' and j['conclusion']=='success']
req(len(checks)==1,'full rebuild job missing')
steps={s['name']:s['conclusion'] for s in checks[0]['steps']}
req(steps.get('Run changed Lean fast check')=='success' and steps.get('Save MGAP4D project olean cache from trusted branches')=='success','new canonical cache not published')
req(any(j['name']=='Publish MCP CI completion receipt' and j['conclusion']=='success' for j in jobs),'publication completion receipt missing')
a=[x for x in get('/actions/runs/'+str(run)+'/artifacts?per_page=100')['artifacts'] if x['name']=='lean-fast-check-log' and not x['expired']]
req(len(a)==1 and a[0].get('digest','').startswith('sha256:'),'publication archive missing')
# curl follows the short-lived signed artifact redirect without forwarding authorization to the storage host.
import subprocess
path=d/'publication.zip'
subprocess.run(['curl','--fail','--silent','--show-error','--location','-H','Authorization: Bearer '+os.environ['GH_TOKEN'],'-H','Accept: application/vnd.github+json',api+'/actions/artifacts/'+str(a[0]['id'])+'/zip','-o',str(path)],check=True)
raw=path.read_bytes();h=hashlib.sha256(raw).hexdigest();req('sha256:'+h==a[0]['digest'],'publication ZIP digest')
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    req(z.testzip() is None and 'lean-fast.log' in z.namelist(),'publication CRC/log')
    log=z.read('lean-fast.log')
    import re
    req(not re.search(rb'(?im)^.*\berror:',log) and b'Build completed successfully' in log,'publication Lean log failure')
(d/'publication-receipt.json').write_text(json.dumps({'canonical':p['baseline_commit'],'run':run,'job':checks[0]['id'],'artifact':a[0]['id'],'zip_sha256':h,'log_sha256':hashlib.sha256(log).hexdigest(),'cache_publication':True,'success':True},indent=2)+'\n')
