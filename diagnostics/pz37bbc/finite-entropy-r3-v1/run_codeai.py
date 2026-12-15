#!/usr/bin/env python3
"""Focused BBC R3 exact-source candidate, with pinned R14 full observation first."""
import hashlib,json,os,time
from pathlib import Path
ROOT=Path.cwd().resolve()
R14=ROOT/"diagnostics/pz37avl/codeai-r14-full-evaluation-v1/run_codeai.py"
raw=R14.read_bytes()
assert hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()=="721c7e7ceca1c47f25f076ee9730e473157c6bd6"
src=raw.decode()
tail="\nwarm.evaluate=evaluate\nraise SystemExit(warm.main())\n"
assert src.endswith(tail)
src=src[:-len(tail)]
assert src.count(r"(p4Q2PZ37AVL_\w+)")==1
src=src.replace(r"(p4Q2PZ37AVL_\w+)",r"(p4Q2PZ37BBC_\w+)",1)
start=src.index("def observe_candidate(")
end=src.index("\ndef lean_name(",start)
block=src[start:end]
assert block.count('"AVLNativeR14"/cid/"Candidate.lean"')==1
assert block.count('rec={"group":"AVL"')==1
block=block.replace('"AVLNativeR14"/cid/"Candidate.lean"','"BBCNativeR3"/cid/"Candidate.lean"',1).replace('rec={"group":"AVL"','rec={"group":"BBC"',1)
src=src[:start]+block+src[end:]
gate='            rec["mcp_gate"]="SUCCESS"\n'
assert src.count(gate)==1
src=src.replace(gate,'''            require(coverage.get("complete") is True and coverage.get("terminal") is True and coverage.get("accounted_declarations")==len(decl) and not coverage.get("all_diagnostics"),"MCP complete diagnostic gate")
            observed_rows={r["name"]:r["axioms"] for r in coverage["rows"] if r["status"]=="AXIOM_OBSERVED_STANDARD_ONLY"}
            require(len(observed_rows)==len(decl) and all(set(v)<={"Classical.choice","Quot.sound","propext"} for v in observed_rows.values()),"MCP standard axiom gate")
            rec["mcp_gate"]="SUCCESS"
''',1)
exec(compile(src,str(R14),"exec"),globals())

def runtime_observation(client,output,cfg):
    # Only actual descendants of the fixed stdio MCP client. Do not read process environments.
    import subprocess
    pid=client.client.process.pid
    processes={}
    for entry in Path('/proc').iterdir():
        if not entry.name.isdigit(): continue
        try:
            status=(entry/'status').read_text()
            pp=int(next(x.split()[1] for x in status.splitlines() if x.startswith('PPid:')))
            args=[x.decode(errors='replace') for x in (entry/'cmdline').read_bytes().split(b'\0') if x]
            processes[int(entry.name)]={'pid':int(entry.name),'ppid':pp,'argv':args,'cwd':os.readlink(entry/'cwd'),'exe':os.readlink(entry/'exe')}
        except (OSError,StopIteration,ValueError): continue
    selected={pid}
    while True:
        nxt=selected|{n for n,v in processes.items() if v['ppid'] in selected}
        if nxt==selected: break
        selected=nxt
    rows=[processes[n] for n in sorted(selected) if n in processes]
    warm.write_json(output/'actual-mcp-processes.json',{'root_pid':pid,'root':str(client.root),'processes':rows})
    # Resolve the Python interpreter from the actually running MCP entrypoint, not a second uvx environment.
    paths=[]
    for row in rows:
        for arg in row['argv']:
            x=Path(arg)
            if x.is_absolute() and x.name in ('lean-lsp-mcp','lean_lsp_mcp') and x.is_file():
                paths.append(x.parent/'python')
        if any('lean-lsp-mcp' in a or 'lean_lsp_mcp' in a for a in row['argv']):
            if row['argv'] and Path(row['argv'][0]).is_absolute() and Path(row['argv'][0]).name.startswith('python'):
                paths.append(Path(row['argv'][0]))
    versions=[]
    for exe in dict.fromkeys(paths):
        if not exe.is_file(): continue
        code="import importlib.metadata as m,json,sys; print(json.dumps({'python':sys.executable,'lean-lsp-mcp':m.version('lean-lsp-mcp'),'leanclient':m.version('leanclient'),'mcp':m.version('mcp')}))"
        r=subprocess.run([str(exe),'-c',code],cwd=client.root,capture_output=True,text=True,timeout=30)
        if r.returncode==0:
            versions.append(json.loads(r.stdout))
    warm.write_json(output/'actual-mcp-package-versions.json',{'observed':versions})
    require(any(all(v.get(k)==x for k,x in cfg['required_versions'].items()) for v in versions),'HOLD_ACTUAL_MCP_PACKAGE_VERSION_UNOBSERVED_OR_CHANGED')
    require(any('serve' in row['argv'] and any('lake' in Path(a).name for a in row['argv']) for row in rows)
            or any('lean' in Path(row['exe']).name and row['cwd']==str(client.root) for row in rows),
            'HOLD_ACTUAL_LSP_PROCESS_UNOBSERVED')

def import_readiness(root,client,pack,output):
    cfg=pack['codeai_repair']; ready=cfg['explicit_build']
    raw=(''.join('import '+m+'\n' for m in pack['imports'])).encode()
    probe=root/'codeai_candidates'/'BBCNativeR3'/'ImportProbe.lean'
    probe.parent.mkdir(parents=True,exist_ok=True)
    probe.write_bytes(raw)
    (output/'MCPImportProbe.lean').write_bytes(raw)
    ensure_mcp(client)
    for i in range(ready['probe_max_calls']):
        warm.require_exact_source(probe,sha(raw))
        take_mcp_budget(client)
        response=call_tool(client.client,'lean_diagnostic_messages',{'file_path':str(probe.relative_to(root)),'timeout_s':ready['probe_timeout_s']})
        warm.write_json(output/('mcp-import-probe-'+str(i+1)+'.json'),response)
        warm.require_exact_source(probe,sha(raw))
        body=structured(response)
        terminal=(body.get('success') is True and body.get('partial') is False and body.get('timed_out') is False
                  and 'still_elaborating_lines' in body and body['still_elaborating_lines'] in (None,[])
                  and body.get('failed_dependencies')==[] and isinstance(body.get('items'),list)
                  and all(x.get('severity') in ('info','hint') for x in body['items']))
        if terminal:
            runtime_observation(client,output,cfg)
            warm.write_json(output/'mcp-import-readiness.json',{'success':True,'source_sha256':sha(raw),'calls':i+1,'session_starts':client.starts,'process_pid':client.client.process.pid,'candidate_evaluated':False})
            return
        if body.get('partial') is not True: break
    raise ValueError('HOLD_EXPLICIT_IMPORT_MCP_READINESS_UNPROVEN')

def evaluate_bbc(root,output,pack,groups,client):
    start=time.monotonic()
    cfg=pack["codeai_repair"]
    client.codeai_same_source_limit=cfg["max_same_source_observations"]
    client.codeai_mcp_limit=cfg["max_mcp_calls"]
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(cfg["internal_gate_order"]==["real_lean_mcp","direct_lean","output"],"gate order")
    lineage=json.loads((output/"draft-root-binding.json").read_text())
    require(lineage["verified"] is True and lineage["canonical"]==pack["baseline_commit"] and lineage["source_changed"] is False and lineage["source_blob"]==pack["groups"][0]["candidates"][0]["blob"]==cfg["draft_lineage"]["blob"],"exact draft root binding")
    hist=json.loads((output/"parent-history-receipt.json").read_text())
    require(hist["canonical"]==pack["baseline_commit"] and hist["actual_archive_checked"] is True and hist["parent_source_blob"]==cfg["parent"]["source_blob"] and hist["independent_members"]==34 and hist["formal_leaf_members"]==8 and hist["nested_crc"]==5 and hist["shared_nested_exact"]==4 and hist["draft_source_unchanged"] is True,"exact BBA history gate")
    parent=json.loads((output/"bba-parent-reobservation.json").read_text())
    publication=json.loads((output/"publication-receipt.json").read_text())
    ready=json.loads((output/"canonical-dependency-prebuild.json").read_text())
    require(parent["canonical"]==publication["canonical"]==pack["baseline_commit"] and parent["source_blob"]==cfg["parent"]["source_blob"] and parent["fresh_new_root_axioms"] is True and parent["actual_archive_checked"] is True and publication["success"] is True and publication["run"]==cfg["baseline_ci"]["publication_run"],"parent and publication gates")
    require(parent["axioms"]=={n:cfg["parent"]["expected_axioms"] for n in cfg["parent"]["declarations"]},"parent exact axiom inventory")
    require(ready["canonical"]==pack["baseline_commit"] and ready["completed"] is True and ready["candidate_evaluated"] is False and ready["command"]==cfg["explicit_build"]["command"],"explicit dependency prebuild gate")
    failure=json.loads((output/"r1-failure-audit.json").read_text())
    old=cfg["previous_failure"]
    require(failure["verified"] is True and failure["head"]==old["head"] and failure["zip_sha256"]==old["zip_sha256"] and failure["source_sha256"]==old["source_sha256"] and failure["diagnostic_lines"]==old["diagnostic_lines"] and failure["theorem_statements_unchanged"]==len(pack["groups"][0]["declarations"]),"exact R1 failure and repair scope gate")
    failure2=json.loads((output/"r2-failure-audit.json").read_text())
    old2=cfg["previous_failure_r2"]
    require(failure2["verified"] is True and failure2["head"]==old2["head"] and failure2["zip_sha256"]==old2["zip_sha256"] and failure2["source_sha256"]==old2["source_sha256"] and failure2["diagnostic_lines"]==old2["diagnostic_lines"] and failure2["theorem_statements_unchanged"]==len(pack["groups"][0]["declarations"]) and failure2["exact_single_repair"] is True and failure2["prior_r1_receipt_exact"] is True,"exact R2 failure and single repair scope gate")
    support=json.loads((output/"bbc-support-reobservation.json").read_text())
    require(support["canonical"]==pack["baseline_commit"] and support["axioms"]=={n:cfg["parent"]["expected_axioms"] for n in cfg["support_declarations"]},"support declarations exact fresh axiom gate")
    try:
        import_readiness(root,client,pack,output)
    except Exception as exc:
        record={"status":"MCP_IMPORT_READINESS_OBSTRUCTION","reason":type(exc).__name__+": "+str(exc),"direct_called":False,"candidate_evaluated":False,"independent_ci_success":False}
        warm.write_json(output/"mcp-import-readiness-obstruction.json",record)
        return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[record],"winners":{},"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}
    # Separate readiness budget (at most three calls) from the unchanged candidate wall budget.
    # All calls still count against the original shared cap of 24.
    start=time.monotonic()
    client.codeai_deadline=start+cfg["max_wall_seconds"]
    require(client.starts==1,"readiness/candidate session mismatch")
    group,entries=groups["BBC"]
    require(len(entries)==1 and cfg["max_candidate_evaluations"]==1,"fixed candidate")
    _,raw=entries[0]
    require(warm.blob(raw)==group["candidates"][0]["blob"],"fixed source")
    decl=group["declarations"]
    require(len(decl)==10,"declaration inventory")
    rec,ob,path,log=observe_candidate(root,client,raw,decl,output/"BBC"/"BBCR3A0","BBCR3A0")
    readiness=json.loads((output/'mcp-import-readiness.json').read_text())
    require(client.starts==1 and client.client.process.pid==readiness['process_pid'],'candidate not observed in readiness session')
    winners={}
    if rec["status"]==warm.GREEN:
        require(rec["gate_order"]==["real_lean_mcp","direct_lean"] and rec["mcp_gate"]==rec["direct_gate"]=="SUCCESS","ordered gates")
        for key in ("full_source_evaluation","direct_full_source_evaluation"):
            c=rec[key]
            require(c["complete"] and c["terminal"] and not c["all_diagnostics"] and len(c["rows"])==len(decl),"full strict audit")
            require(all(row["status"]=="AXIOM_OBSERVED_STANDARD_ONLY" and set(row["axioms"])<={"Classical.choice","Quot.sound","propext"} for row in c["rows"]),"standard axiom sets")
        green=output/"GREEN";green.mkdir(exist_ok=False)
        (green/"BBC.lean").write_bytes(raw)
        warm.require_exact_source(green/"BBC.lean",sha(raw))
        rec["gate_order"].append("output")
        warm.write_json(green/"receipt.json",rec)
        winners["BBC"]=sha(raw)
    else:
        warm.write_json(output/"internal-obstruction.json",{"source_sha256":sha(raw),"record":rec,"independent_ci_success":False})
    return {"baseline_commit":pack["baseline_commit"],"head":os.environ.get("EXACT_HEAD"),"records":[rec],"winners":winners,"mcp_client_starts":client.starts,"mcp_calls":client.calls,"elapsed_candidate_seconds":round(time.monotonic()-start,3),"independent_ci_success":False,"source_promoted":False,"memory_promoted":False}

warm.evaluate=evaluate_bbc
raise SystemExit(warm.main())
