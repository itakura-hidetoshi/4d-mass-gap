import hashlib,json,os,pathlib,sys,zipfile
d=pathlib.Path(sys.argv[1]); p=json.load(open(os.environ['PACK'])); c=p['codeai_repair']['r2_obstruction']
h=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
archive=d/'bax-r2-obstruction.zip'; raw=archive.read_bytes()
req(len(raw)==c['bytes'] and h(raw)==c['zip_sha256'],'R2 ZIP binding')
with zipfile.ZipFile(archive) as z:
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist()))==c['entries'],'R2 ZIP CRC/scope')
    prefix='BAX/BAXR2A0/'
    for n,k in [('fixed-pack.json','pack_sha256'),('summary.json','summary_sha256'),(prefix+'receipt.json','receipt_sha256'),(prefix+'Candidate.lean','candidate_sha256'),('canonical-dependency-prebuild.json','prebuild_receipt_sha256'),('canonical-dependency-prebuild.log','prebuild_log_sha256')]:
        req(h(z.read(n))==c[k],'R2 member mismatch '+n)
    req(z.read(prefix+'Candidate.lean')==pathlib.Path(p['groups'][0]['candidates'][0]['path']).read_bytes(),'R2 fixed source')
    log=z.read('canonical-dependency-prebuild.log').decode().strip()
    req(log=='Build completed successfully (0 jobs).','R2 zero-job prebuild not observed')
    s=json.loads(z.read('summary.json')); q=s['records'][0]
    req(s['head']==c['head'] and s['baseline_commit']==p['baseline_commit'] and s['baseline_tree_preserved'] and not s['winners'] and s['mcp_calls']==16,'R2 run binding')
    req(q['status']=='MCP_OBSTRUCTION' and c['obstruction'] in q['mcp_obstruction'] and q['direct_called'] is False and q['full_source_evaluation']['accounted_declarations']==0 and q['full_source_evaluation']['terminal'] is False,'R2 obstruction')
    rows=[]
    for i in range(1,17):
        j=json.loads(z.read(prefix+f'mcp-observation-{i}.json'))['result']['structuredContent']['result']
        req(j['partial'] is True and j['timed_out'] is True and j['success'] is False and j['still_elaborating_lines']==[[1,126]],'R2 partial observation')
        rows.append({'index':i,'items':j['items']})
    req(any('Built MGAP4D.' in x['message'] for row in rows for x in row['items']),'R2 actual dependency build missing')
    req(not any('Candidate.olean' in n for n in z.namelist()),'R2 candidate was built')
(d/'bax-r2-obstruction-replay.json').write_text(json.dumps({'head':c['head'],'zip_sha256':c['zip_sha256'],'verified':True,'zero_jobs':True,'direct_called':False,'mcp_calls':16,'observations':rows},indent=2)+'\n')
