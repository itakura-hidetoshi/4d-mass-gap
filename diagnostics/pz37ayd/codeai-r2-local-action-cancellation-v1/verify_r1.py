#!/usr/bin/env python3
"""Replay all three R1 terminal full-source observations and the bounded warning repair."""
import hashlib,io,json,os,re,urllib.request,urllib.error,zipfile
from pathlib import Path
from collections import Counter
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
root=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]
pack=json.loads(Path(os.environ["PACK"]).read_text())
p=pack["prior_terminal"]
out=Path(os.environ["RUNNER_TEMP"])/"warm-evidence"
out.mkdir(parents=True,exist_ok=True)
headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json"}
def get(path):
    with urllib.request.urlopen(urllib.request.Request(root+path,headers=headers),timeout=30) as r:
        return json.load(r)
run=get("/actions/runs/"+str(p["run"]))
assert run["head_sha"]==p["head"] and run["status"]=="completed" and run["conclusion"]=="failure"
job=next(j for j in get("/actions/runs/"+str(p["run"])+"/jobs")["jobs"] if j["id"]==p["job"])
steps={s["name"]:s["conclusion"] for s in job["steps"]}
assert job["conclusion"]=="failure" and steps["Preserve all candidate and cache evidence"]=="success"
assert steps["Evaluate full source before any CodeAI repair; MCP first and direct Lean second"]=="failure"
art=get("/actions/artifacts/"+str(p["artifact"]))
assert art["id"]==p["artifact"] and art["workflow_run"]["id"]==p["run"] and art["workflow_run"]["head_sha"]==p["head"]
assert art["size_in_bytes"]==p["zip_bytes"] and art["digest"]=="sha256:"+p["zip_sha256"] and not art["expired"]
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
req=urllib.request.Request(root+"/actions/artifacts/"+str(p["artifact"])+"/zip",headers=headers)
try:
    urllib.request.build_opener(NoRedirect()).open(req,timeout=30)
    raise RuntimeError("expected archive redirect")
except urllib.error.HTTPError as e:
    assert e.code in (301,302,303,307,308)
    location=e.headers["Location"]
assert location.startswith("https://") and 0<p["zip_bytes"]<=10000000
with urllib.request.urlopen(location,timeout=60) as r:
    raw=r.read(p["zip_bytes"]+1)
assert len(raw)==p["zip_bytes"] and sha(raw)==p["zip_sha256"]
(out/"prior-r1.zip").write_bytes(raw)
std={"Classical.choice","Quot.sound","propext"}
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    assert z.testzip() is None and len(z.namelist())==p["entries"] and len(set(z.namelist()))==p["entries"]
    def read(name,digest):
        b=z.read(name);assert sha(b)==digest,name
        return json.loads(b)
    def response(env,structured_key=None):
        result=env["result"]
        body=json.loads(result["content"][0]["text"])
        assert result["isError"] is False
        expected=result["structuredContent"]
        if structured_key is not None: expected=expected[structured_key]
        assert body==expected
        return body
    assert z.read("fixed-head.txt").decode().strip()==p["head"]
    oldpack=read("fixed-pack.json",p["pack_sha256"])
    compare=json.loads(json.dumps(pack));del compare["prior_terminal"]
    compare["groups"][0]["candidates"]=oldpack["groups"][0]["candidates"]
    assert compare==oldpack
    decl=pack["groups"][0]["declarations"]
    assert len(decl)==17
    summary=read("summary.json",p["summary_sha256"])
    parent=read("baseline-cache-receipt.json",p["baseline_receipt_sha256"])
    assert parent["runtime"]["head_sha"]==pack["baseline_commit"]
    trans=read("internal-transitions.json",p["transitions_sha256"])
    assert summary["internal_repair_transitions"]==trans and summary["winners"]=={} and summary["head"]==p["head"]
    assert summary["mcp_calls"]==5 and summary["mcp_client_starts"]==1
    trials=response(read("internal-repair/AYDR1A0/line-128/trials.json",p["trials_sha256"]))
    goal=response(read("internal-repair/AYDR1A0/line-128/goal.json",p["goal_sha256"]))
    assert goal["line_context"]=="  exact pos_of_mul_pos_left h hpos.le" and goal["goals_before"]
    valid=[x["snippet"] for x in trials["items"] if x["timed_out"] is False and x["goals"]==[] and not any(d["severity"] in ("error","warning") for d in x["diagnostics"])]
    assert valid==["aesop","exact?"]
    sources={};maps_by_id={};records=[];protected={};classifications={}
    for i,c in enumerate(p["candidates"]):
        cid=c["id"];prefix="AYD/"+cid+"/"
        source=z.read(prefix+"Candidate.lean")
        assert blob(source)==c["blob"] and sha(source)==c["source_sha256"] and len(source.splitlines())==p["source_lines"]
        sources[cid]=source
        assert trans[i]["candidate"]==cid and trans[i]["source_sha256"]==sha(source)
        if i:
            t=trans[i]
            assert t["origin"]=="observed_mcp_trial" and t["prior_sha256"]==sha(sources["AYDR1A0"])
            assert t["new_text"].strip()==valid[i-1] and t["new_blob"]==blob(source)
            old=t["old_text"].encode();new=t["new_text"].encode()
            assert sources["AYDR1A0"].count(old)==1 and sources["AYDR1A0"].replace(old,new,1)==source
        body=response(read(prefix+"mcp-observation-1.json",c["raw_mcp_sha256"]),"result")
        cov=read(prefix+"full-source-evaluation.json",c["coverage_sha256"])
        rec=read(prefix+"receipt.json",c["receipt_sha256"])
        plan=read("internal-repair/"+cid+"/whole-source-repair-plan.json",c["plan_sha256"])
        assert body["partial"] is False and body["timed_out"] is False and body["success"] is c["success"] and body["still_elaborating_lines"] in (None,[]) and body["failed_dependencies"]==[]
        maps={}
        for item in body["items"]:
            for name,ax in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",item["message"]):
                assert name not in maps
                maps[name]=sorted({x.strip() for x in ax.split(",") if x.strip()})
        assert set(maps)==set(decl) and maps=={r["name"]:r["axioms"] for r in cov["rows"]}
        assert cov["complete"] and cov["terminal"] and cov["observed_scope"]==[1,p["source_lines"]] and cov["accounted_declarations"]==17 and cov["source_sha256"]==sha(source)
        assert rec["full_source_evaluation"]==cov and rec["gate_order"]==["real_lean_mcp"] and rec["direct_called"] is False and rec["mcp_gate"]=="HOLD"
        assert plan["rows"]==cov["rows"] and plan["scope"]==cov["observed_scope"] and plan["all_diagnostics"]==cov["all_diagnostics"] and plan["source_sha256"]==sha(source)
        diagnostics=[dict(x,origin="real_lean_mcp") for x in body["items"] if x["severity"] in ("error","warning")]
        assert diagnostics==cov["all_diagnostics"] and [[d["line"],d["severity"]] for d in diagnostics]==c["diagnostics"]
        assert "unused in theorem" in diagnostics[0]["message"] and "p4Q2PZ37AYD_action_cont" in diagnostics[0]["message"] and "[NeZero n]" in diagnostics[0]["message"]
        classes=plan["classifications"]
        assert Counter(classes.values())==c["classes"] and classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_action_cont"]=="warning"
        if i==0:
            assert classes["MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_local_normalizer_pos"]=="direct" and "sorryAx" in maps["MGAP4D.MathlibAnalytic.p4Q2PZ37AYD_local_normalizer_pos"]
        good={k:v for k,v in maps.items() if set(v)<=std}
        assert all(good.get(k)==v for k,v in protected.items())
        protected.update(good)
        assert protected==plan["protected_axioms"] and len(protected)==(16 if i==0 else 17)
        maps_by_id[cid]=maps;records.append(rec);classifications[cid]=classes
    assert summary["records"]==records and len(protected)==17
    assert maps_by_id["AYDR1A1"]==maps_by_id["AYDR1A2"]==protected
    preserved=read("observed-axiom-preservation.json",p["preservation_sha256"])
    assert preserved["axioms"]==protected and preserved["candidate"]=="AYDR1A2"
    assert preserved["source_sha256"]==sha(sources["AYDR1A2"])
    chosen=sources[p["selected"]]
    assert p["selected"]=="AYDR1A1"
    old=p["edit"]["old"].encode();new=p["edit"]["new"].encode()
    assert chosen.count(old)==1
    patched=chosen.replace(old,new,1)
    entry=pack["groups"][0]["candidates"][0]
    assert patched==Path(entry["path"]).read_bytes() and blob(patched)==entry["blob"]==p["new_blob"]
    assert len(patched.splitlines())==p["new_lines"] and sha(patched)==p["new_sha256"]
    evidence={"status":"SUCCESS","prior_run":p["run"],"prior_job":p["job"],"prior_artifact":p["artifact"],"prior_zip_sha256":sha(raw),"selected":p["selected"],"selected_sha256":sha(chosen),"new_sha256":sha(patched),"new_blob":blob(patched),"classifications":classifications,"protected_axioms":protected,"raw_axiom_maps":maps_by_id,"edit":p["edit"]}
    (out/"prior-r1-terminal.json").write_text(json.dumps(evidence,sort_keys=True,indent=2)+"\n")
    (out/"prior-r1-candidate.lean.txt").write_bytes(chosen)
print("AYD_R1_TERMINAL_REPAIR_BINDING_SUCCESS: all three sources, 51/51 maps, 17 protected, two zero-goal tactics, one warning repair",flush=True)
