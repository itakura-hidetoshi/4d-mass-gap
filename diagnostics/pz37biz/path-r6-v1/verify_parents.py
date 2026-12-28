#!/usr/bin/env python3
"""Bind exact BIY publication, certified source, archived lineage, and reobserve 13 declarations."""
import hashlib, io, json, os, pathlib, re, subprocess, sys, urllib.request, zipfile
from pathlib import Path
p=json.load(open(os.environ["PACK"])); cfg=p["codeai_repair"]; par=cfg["parent"]; pub=cfg["baseline_ci"]
d=Path(sys.argv[2]); d.mkdir(parents=True,exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
def req(ok,msg):
    if not ok: raise RuntimeError(msg)
def write(name,obj): (d/name).write_text(json.dumps(obj,indent=2,sort_keys=True)+"\n")
def git(*args): return subprocess.check_output(["git",*args],text=True).strip()
def api(path):
    url=os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+path
    q=urllib.request.Request(url,headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json","User-Agent":"biy-exact-parent-gate"})
    with urllib.request.urlopen(q,timeout=120) as x: return json.load(x)
def archive(laber,aid,digest,run):
    meta=api("/actions/artifacts/"+str(aid))
    req(not meta["expired"] and meta["digest"]=="sha256:"+digest and meta["workflow_run"]["id"]==run and meta["workflow_run"]["head_sha"]==api("/actions/runs/"+str(run))["head_sha"],"artifact origin "+laber)
    path=d/(laber+".zip")
    subprocess.run(["curl","--fail","--silent","--show-error","--location","--retry","2","--max-time","300","-H","Authorization: Bearer "+os.environ["GH_TOKEN"],"-H","Accept: application/vnd.github+json",os.environ["GITHUB_API_URL"]+"/repos/"+os.environ["GITHUB_REPOSITORY"]+"/actions/artifacts/"+str(aid)+"/zip","-o",str(path)],check=True)
    raw=path.read_bytes()
    req(H(raw)==digest and len(raw)==meta["size_in_bytes"],"artifact bytes "+laber)
    z=zipfile.ZipFile(io.BytesIO(raw))
    req(z.testzip() is None and len(z.namelist())==len(set(z.namelist())),"archive integrity "+laber)
    return z
def axioms(text):
    return {n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text) if n in par["declarations"]}
def clean(text):
    return not re.search(r"(?m)^(?:error:|[^:\n]+:\d+:\d+:\s*error:)",text)
expected={n:par["expected_axioms"] for n in par["declarations"]}
parent=Path(p["imports"][0].replace(".","/")+".lean")
def blob(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def run_ok(run_id,head,event):
    r=api("/actions/runs/"+str(run_id))
    req(r["head_sha"]==head and r["event"]==event and r["status"]=="completed" and r["conclusion"]=="success","exact successful run "+str(run_id))
    return r
def job_ok(run_id,job_id,runner,steps):
    jobs=api("/actions/runs/"+str(run_id)+"/jobs?per_page=100")["jobs"]
    found=[j for j in jobs if j["id"]==job_id]
    req(len(found)==1 and found[0]["conclusion"]=="success" and type(found[0]["runner_id"]) is int and found[0]["runner_id"]>0 and (runner is None or found[0]["runner_id"]==runner),"exact successful job "+str(job_id))
    st={s["name"]:s["conclusion"] for s in found[0]["steps"]}
    req(all(st.get(n)=="success" for n in steps),"required job steps "+str(job_id))
    return found[0]
if sys.argv[1]=="history":
    req(pub["canonical"]==p["baseline_commit"] and pub["conclusion"]=="success","publication root")
    req(git("rev-parse",p["baseline_commit"]+"^{tree}")==cfg["baseline_tree"],"fixed canonical tree")
    req(git("hash-object",str(parent))==par["source_blob"] and H(parent.read_bytes())==par["source_sha256"],"exact canonical parent source")
    pr=api("/pulls/"+str(par["formal_pr"]))
    req(pr["merged"] is True and pr["merge_commit_sha"]==p["baseline_commit"] and pr["head"]["sha"]==par["formal_head"] and pr["base"]["ref"]==cfg["baseline_branch"],"formal merge binding")
    merge=api("/git/commits/"+p["baseline_commit"])
    test=api("/git/commits/"+par["test_merge"])
    req(merge["tree"]["sha"]==test["tree"]["sha"]==cfg["baseline_tree"] and [x["sha"] for x in merge["parents"]]==[par["prior_root"],par["formal_head"]] and [x["sha"] for x in test["parents"]]==[par["prior_root"],par["formal_head"]],"formal merge/test tree binding")
    run=run_ok(pub["publication_run"],p["baseline_commit"],"push")
    req(run["path"]==".github/workflows/pr-lean-fast-check.yml","publication workflow")
    job_ok(pub["publication_run"],pub["publication_job"],pub["publication_runner"],pub["publication_required_steps"])
    jobs=api("/actions/runs/"+str(pub["publication_run"])+"/jobs?per_page=100")["jobs"]
    req(any(j["id"]==pub["publication_receipt_job"] and j["name"]=="Publish MCP CI completion receipt" and j["conclusion"]=="success" for j in jobs),"publication completion receipt")
    req(any(j["name"]=="Changed Lean fast check" and j["conclusion"]=="skipped" for j in jobs),"publication used exact relay")
    run_ok(par["formal_run"],par["formal_head"],"pull_request")
    job_ok(par["formal_run"],par["formal_job"],par["formal_runner"],["Run changed Lean fast check","Prepare independently checked added-leaf delta","Publish certified added-leaf delta"])
    run_ok(par["independent_run"],par["independent_head"],"pull_request")
    job_ok(par["independent_run"],par["independent_job"],par["independent_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve full lane evidence"])
    run_ok(par["sandbox_run"],par["sandbox_head"],"pull_request")
    job_ok(par["sandbox_run"],par["sandbox_job"],par["sandbox_runner"],["Actual same-session Lean MCP full-source observation then direct Lean","Preserve full lane evidence"])
    req(par["sandbox_runner"]!=par["independent_runner"],"distinct parent runners")
    with archive("biy-publication",pub["publication_artifact"],pub["publication_zip_sha256"],pub["publication_run"]) as z:
        req((d/"biy-publication.zip").stat().st_size==pub["publication_zip_bytes"] and set(z.namelist())=={"verified-receipt.json","published-receipt.json"},"publication inventory")
        v=z.read("verified-receipt.json"); w=z.read("published-receipt.json")
        req(H(v)==pub["verified_receipt_sha256"] and H(w)==pub["published_receipt_sha256"],"publication member hashes")
        vr=json.loads(v); wr=json.loads(w)
        req(wr=={**vr,"cache_validation":"exact_no_build_imports_success"},"no-build publication binding")
        req(vr["merged_commit"]==p["baseline_commit"] and vr["head"]==par["formal_head"] and vr["test_merge"]==par["test_merge"] and vr["base"]==par["prior_root"] and vr["binding"]["tree"]==cfg["baseline_tree"] and vr["binding"]["math_tree"]==p["baseline_mgap4d_tree"] and vr["artifact_id"]==par["formal_leaf_artifact"] and vr["artifact_digest"]=="sha256:"+par["formal_leaf_zip_sha256"] and vr["run_id"]==par["formal_run"] and vr["independent_job_id"]==par["formal_job"] and vr["pr"]==par["formal_pr"] and vr["audit"]==expected and vr["leaves"]==[str(parent)],"publication source and audit")
    with archive("biy-formal-leaf",par["formal_leaf_artifact"],par["formal_leaf_zip_sha256"],par["formal_run"]) as z:
        raw=z.read("receipt.json"); fr=json.loads(raw)
        req(H(raw)==par["formal_leaf_receipt_sha256"] and (d/"biy-formal-leaf.zip").stat().st_size==par["formal_leaf_zip_bytes"] and all(vr[k]==v for k,v in fr.items()),"formal receipt exact equality")
        req(len(fr["files"])==8 and set(z.namelist())=={"receipt.json"}|{"delta/"+f["path"] for f in fr["files"]},"formal leaf coverage")
        for f in fr["files"]:
            b=z.read("delta/"+f["path"]); req(len(b)==f["size"] and H(b)==f["sha256"],"formal leaf bytes "+f["path"])
        req([f["sha256"] for f in fr["files"] if f["path"].endswith(".olean")]==[par["parent_olean_sha256"]],"published parent olean hash")
    sys.path.insert(0,str(Path("scripts").resolve()))
    import lean_paired_r14 as pair
    artifacts=par["artifacts"]
    def fetch(aid):
        meta=artifacts[str(aid)]
        return archive("biy-"+str(aid),aid,meta["digest"][7:],meta["run"])
    with fetch(par["receipt_id"]) as rz:
        raw=rz.read("paired-receipt.json")
        ir=json.loads(raw)
        req(H(raw)==par["independent_receipt_sha256"] and ir["independent_ci_success"] is True and ir["benchmark"] is False and ir["policy"]==ir["head"]==par["sandbox_head"] and ir["run"]==par["sandbox_run"] and ir["root"]==par["math_root"] and ir["source_blob"]==par["source_blob"],"paired parent binding")
    job_ok(ir["run"],par["comparison_job"],None,["Compare exact source, ordered audits, runner identities and archive digests"])
    packraw=subprocess.check_output(["git","show",ir["head"]+":diagnostics/pz37biy/path-r3-v1/pack-r3.json"])
    pp=json.loads(packraw)
    gg,=pp["groups"]
    cc,=gg["candidates"]
    req(cc["blob"]==par["source_blob"] and pp["baseline_commit"]==ir["root"] and pp["codeai_repair"]["required_versions"]==pair.VERSIONS,"parent pack")
    spec=(packraw,pp,gg,cc,parent.read_bytes())
    for lane,l in ir["lanes"].items():
        req(l["runner_id"]==par[lane+"_runner"] and l["id"]==par[lane+"_job"] and l["artifact"]==par[lane+"_artifact"] and l["audit"]["axioms"]==expected,"runner identity and axioms")
        with fetch(l["artifact"]) as z:
            req(all(l[k]==v for k,v in pair.check(z,spec,ir["head"]).items()),"R14 full archive verification")
    pair.compare(ir["lanes"]["sandbox"],ir["lanes"]["independent"])
    with fetch(par["log_id"]) as z:
        log=z.read("lean-fast.log")
        req(H(log)==par["log_sha256"] and axioms(log.decode())==expected and b"Build completed successfully" in log and b"Lean forbidden-token audit passed" in log,"formal log")
    candidate=p["groups"][0]["candidates"][0]
    srcbytes=Path(candidate["path"]).read_bytes()
    req(re.findall(rb"(?m)^set_option quotPrecheck (.*)",srcbytes)==[b"false",b"true"]*9 and "set_option quotPrecheck false\nlocal notation \"MidZ\" => (fun i : Ix => Arm (i,1))\nlocal notation \"SixZ\" => (Finset.image MidZ Finset.univ)\nlocal notation \"EndZ\" => (fun (U : Cfg) (i : Ix) (j : Fin 3) => InvT i.2 (U (Arm (i,j))))\nlocal notation \"LabZ\" => (fun (U : Cfg) (i : Ix) => EndZ U i 0)\nlocal notation \"BaseZ\" => (fun (U : Cfg) (i : Ix) => EndZ U i 2)\nlocal notation \"PhiZ\" => (fun (a b : G) (x : G) => a*x⁻¹*b⁻¹)\nlocal notation \"PermZ\" => (fun (g : GRS) (i : Ix) => RotS (InvH g) i)\nlocal notation \"ChartZ\" => (fun (a b : Ix → G) (y : Ix → G) (i : Ix) => PhiZ (a i) (b i) (y i))\nlocal notation \"DoZ\" => (fun (a b : Ix → G) (g : GRS) (y : Ix → G) =>\n  ChartZ (fun i => (b i)⁻¹) (fun i => (a i)⁻¹) (fun i => ChartZ a b y (PermZ g i)))\nlocal notation \"StarZ\" => (fun n : ℕ => Fin n × (Fin 3 → Fin (n-1)))\nlocal notation \"CenterZ\" => (fun (n : ℕ) (z : StarZ n) =>\n  (Fin.cons (2*(z.1.val : ℤ)) (fun j => 2*((z.2 j).val : ℤ)+1) : Site))\nlocal notation \"FaceZ\" => (fun (n : ℕ) (z : StarZ n) (i : Ix) =>\n  ((CenterZ n z + (Fan i).1,(Fan i).2) : IP))\nset_option quotPrecheck true".encode() in srcbytes and "set_option quotPrecheck false\nlocal notation \"StripY\" => (fun L : ℕ => (PlaneP × Fin L × Fin L) × (Fin L ⊕ Fin (L-1)))\nlocal notation \"RimY\" => (fun L : ℕ => StripY L ⊕ (Fin 12 × Fin L × Fin L × Fin L))\nlocal notation \"FieldY\" => (fun (L : ℕ) (D : Finset IE) (E : EO L ≃ ↥D) (x : ↥D → G) (e : EO L) => x (E e))\nlocal notation \"FracY\" => (fun r : ℝ => (1-r)/(1+r))\nlocal notation \"AmpY\" => (fun (b : ℝ) (i j : Ix) => Real.exp ((if i.2 = j.2 then 112 else 144)*|b|))\nlocal notation \"TailY\" => (fun (f r : Cfg → ℝ) (t : ℝ) (U : Cfg) =>\n  if t < |Real.log (r U)| then (f U)^2 else 0)\nset_option quotPrecheck true".encode() in srcbytes and "set_option quotPrecheck false\nlocal notation \"FX\" => (fun L : ℕ => VO L × PlaneP)\nlocal notation \"MX\" => (fun L : ℕ => Finset (FX L))\nlocal notation \"RX\" => (fun (L : ℕ) (k : Fin 4) (p : FX L) =>\n  ((RefW L k 0 p.1 (AxisP p.2) (SideP p.2),p.2) : FX L))\nlocal notation \"PX\" => (fun (L : ℕ) [NeZero L] (n : ℕ) (k : Fin 4) (s : Bool) =>\n  InQ L (ClosedQ L n k s))\nlocal notation \"CopyX\" => (fun {α : Type} [DecidableEq α] (R : α → α) (P : α → Prop)\n  [DecidablePred P] (M : Finset α) => M.filter P ∪ (M.filter P).image R)\nlocal notation \"CoefX\" => (fun {α : Type} [DecidableEq α] (M : Finset α) (p : α) =>\n  if p ∈ M then (1/2 : ℝ) else 1)\nlocal notation \"BX\" => (fun L : ℕ => VO L × (Fin 4 → Fin (L+1)))\nlocal notation \"VolX\" => (fun (L : ℕ) (b : BX L) => ∏ d, (b.2 d).val)\nlocal notation \"OccX\" => (fun (L : ℕ) (M : MX L) (t : VO L) =>\n  ∃ p ∈ M, TouchW L p.1 (AxisP p.2) (SideP p.2) t)\nlocal notation \"ValidX\" => (fun (L : ℕ) [NeZero L] (M : MX L) (b : BX L) =>\n  ∀ t : VO L, (∀ d, (t d - b.1 d).val < (b.2 d).val) → OccX L M t)\nlocal notation \"BoxesX\" => (fun (L : ℕ) [NeZero L] (M : MX L) =>\n  Finset.univ.filter (ValidX L M))\nlocal notation \"RankX\" => (fun (L : ℕ) [NeZero L] (M : MX L) =>\n  (BoxesX L M).sup (VolX L))\nlocal notation \"TrX\" => (fun (L : ℕ) (a : VO L) (p : FX L) => ((p.1-a,p.2) : FX L))\nlocal notation \"ActX\" => (fun (L : ℕ) [NeZero L] (M : MX L) (U : EO L → G) =>\n  ∑ p, CoefX M p * WQ L U p)\nlocal notation \"ZX\" => (fun (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) =>\n  ∫ U, Real.exp (-(b * ActX L M U)) ∂HPi (EO L))\nlocal notation \"FreeX\" => (fun (L : ℕ) [NeZero L] (b : ℝ) (M : MX L) =>\n  Real.log (ZX L b M) - Real.log (ZX L b ∅))\nset_option quotPrecheck true".encode() in srcbytes and  "set_option quotPrecheck false\nlocal notation \"LawH\" => (fun (T : GRS → Cfg → Cfg) =>\n  (∀ g, GoodV FullT (T g)) ∧ (∀ U, T (false,0,false) U = U) ∧\n  (∀ g h U, T g (T h U) = T (CompS g h) U))\nset_option quotPrecheck true".encode() in srcbytes and "set_option quotPrecheck false\nlocal notation \"OnJ\" => (fun (A : EdgesJ) (F : FlowI) => ∀ u v : Ix, (u,v) ∉ A → F u v = 0)\nlocal notation \"GapJ\" => (fun (A : EdgesJ) (c : ℝ) =>\n  ∀ f : PotJ, c * NormJ (GradJ A f) ≤ SqJ (LapJ A f))\nset_option quotPrecheck true".encode() in srcbytes and all(s.encode() in srcbytes for s in ["set_option quotPrecheck false\nlocal notation \"DistX\" => (fun (l i : GridX) =>\n  (((l 0 - i 0).natAbs : ℝ) + (l 1 - i 1).natAbs + (l 2 - i 2).natAbs))\nset_option quotPrecheck true","set_option quotPrecheck false\nlocal notation \"NearX\" => (fun (μ : Measure Cfg) (M a C u : ℝ) =>\n  ∃ (t : Finset ℕ) (p : ℕ → KeysX) (w : ℕ → Obs) (L : KeysX → ℝ) (R H : ℝ),\n    M = (∑ n ∈ t, TermX μ (Prod.fst (p n)) (Prod.snd (p n)) (w n)) + R ∧\n    (∀ q, 0 ≤ L q) ∧\n    (∀ q : KeysX, MeasurePreserving (SwapV (Prod.fst q) (Prod.snd q)) μ μ ∧\n      ∃ g : Cfg → ℝ, (∀ U, g (SwapV (Prod.fst q) (Prod.snd q) U) = g U) ∧\n        ∀ U, |(GroupX t p w q) U - g U| ≤ a*(L q*u)) ∧\n    |R| ≤ a*H*u ∧ 12*(∑ q, L q) + H ≤ C)\nset_option quotPrecheck true","set_option quotPrecheck false\nlocal notation \"RowX\" => (fun (s : Finset GridX) (i : GridX) (F : GridX → ℝ) (b : GridX → GridX) (a m : ℝ) =>\n  ∑ l ∈ s, a^3 * Real.exp ((m/2*a)*DistX l i) * |∑ k ∈ s, if b k = l then F k else 0|)\nset_option quotPrecheck true"]) and "set_option quotPrecheck false\nlocal notation \"GoodV\" => (fun (D : Finset IE) (T : Cfg → Cfg) =>\n  Continuous T ∧ ∀ A : Cfg, ∃ S : (↥D → G) → (↥D → G),\n    MeasurePreserving S (HaarU D) (HaarU D) ∧ ∀ x, T (Patch D A x) = Patch D A (S x))\nset_option quotPrecheck true\n".encode() in srcbytes and blob(srcbytes)==candidate["blob"],"exact source binding")
    earlier=[[1,"29aec0d2b9750a17454404398f9ad355f3bedd54",52207223619,"4dca1f92beb0e039921f479374104d880d4903a6",[[18015556732,"713cfea8d4b292c9713e77649ece1dd9656a07b2fa521791c42c5bcb36fbbc53","independent","4927f3af58c850e8a5530ec7286d3c20918553c20cb7ecdb82f94f0b758cd4d2"],[18014039403,"41a9711e764a8f7736dd0390fad7498bddc710c5d8ab2aa8f9feb1efa458bfb4","sandbox","4927f3af58c850e8a5530ec7286d3c20918553c20cb7ecdb82f94f0b758cd4d2"]],"BIZR1A0"],[2,"d035e87aeeea1599f2c365e5a94559d365cab1f7",52208755972,"5950c41df00e2db48c6b7715c59df98500bdede0",[[18016280220,"16da6301801d522529a59d872732d464371db2381c1202e7677d310f936ff458","independent",""],[18016190150,"565b5585c164ffc0bd2adfe12448cbd712ec6ec31792d6009e2fc06f2188063e","sandbox",""]],"BIZR2A0"],[3,"2c87692484829f30b3818a14cc54f75d6f91892b",52208957036,"393bb329b45caa0c7319b0dd944b35657606c838",[[18016351190,"3b5042d34134445cd500ef23c696e68dd789af397ab403d92d29e7e0384d7b7f","sandbox","9d3047528a63fd1f8332924395ee1f12ab1ec297449b02e7a65f0bbe6d74bc1c"],[18015423203,"31a6aa38087356fbd7a17ddb3143e071419eae4c01942cbc4881854e83380463","independent","9d3047528a63fd1f8332924395ee1f12ab1ec297449b02e7a65f0bbe6d74bc1c"]],"BIZR3A0"],[4,"ee1e0feccc44d74ee85d517dedd71372e9b6177f",52210411197,"fe397430fbd5f30633bb0e5579358e8ad468c9a1",[[18016970670,"ab5d8dd0f537ecbe86b26827df3587d09530da03bf4af30db983fd161df72cb9","sandbox","f500af1fac81ce622e7542130e3bd62bd842c3527a7f299c217a2dedda0ba62d"],[18015904043,"bd157b44d6a780c9b6455490e725a3a9309434cddffd51a715ad159ef93ca0b1","independent","f500af1fac81ce622e7542130e3bd62bd842c3527a7f299c217a2dedda0ba62d"]],"BIZR4A0"],[5,"65de9374ea8449be1cab26ddfb5a513c635ec6f6",52211840422,"b63e952bf507ec6df6506967fc8b2e352c42a10c",[[18017535781,"05306e43677799c5e26fc9c14118858e5798367d9fdc6daa2f56669c68e45b13","independent","8a8891fc816db81f8f6cc139ac3e62fa38595f1889f30be62554350570a32dc2"],[18017256803,"89ede16a29ac6c301e4a025b244baf0c7f33eabc169daf6ee2093989c8f4391b","sandbox","8a8891fc816db81f8f6cc139ac3e62fa38595f1889f30be62554350570a32dc2"]],"BIZR5A0"]]
    for rev,oldhead,runid,oldblob,lanes,cid in earlier:
        prefix=f"diagnostics/pz37biz/path-r{rev}-v1/"
        old=subprocess.check_output(["git","show",oldhead+":"+prefix+"candidate.lean.txt"])
        req(blob(old)==oldblob,"prior source")
        decl=lambda b: re.findall(rb"(?ms)^theorem .*? :=(?: by)?\n",b)
        fixed=decl(old)
        raw_matches=sum(x==y for x,y in zip(fixed,decl(srcbytes)))
        req(fixed==decl(srcbytes) and len(fixed)==len(p["groups"][0]["declarations"]),"same inventory and headers")
        rr=api("/actions/runs/"+str(runid))
        req(rr["head_sha"]==oldhead and rr["conclusion"]=="failure","repair origin")
        evidence={}
        for aid,digest,lane,eh in lanes:
            label=f"biz-r{rev}-"+lane
            with archive(label,aid,digest,runid) as z:
                req(z.read("fixed-head.txt").decode().strip()==oldhead,"prior head")
                addr=f"BIZ/{cid}/"
                if eh:
                    req(z.read(addr+"Candidate.lean")==old and H(z.read(addr+"full-source-evaluation.json"))==eh,"prior observation")
                evidence[lane]=dict(id=aid,sha256=digest,diagnostic=eh)
            (d/(label+".zip")).unlink()


        write(f"biz-r{rev}-repair.json",dict(project_revision=rev,prior_count=len(fixed),new_count=len(decl(srcbytes)),head=oldhead,run=runid,old_blob=oldblob,new_blob=blob(srcbytes),lanes=evidence,raw_headers_equal=raw_matches,alpha_renames=len(fixed)-raw_matches,statements_preserved=sum(x==y for x,y in zip(fixed,decl(srcbytes))),spacing_corrections=0,candidate=cid))




    write("parent-history-receipt.json",{"canonical":p["baseline_commit"],"actual_archive_checked":True,"parent_source_blob":par["source_blob"],"parent_axioms":expected,"publication_run":pub["publication_run"],"formal_leaf_members":8,"paired_verified":True,"failure_archives":0,"prior_lane_archives":2*len(earlier)})
    write("verified-archive-index.json",{path.name:{"bytes":path.stat().st_size,"sha256":H(path.read_bytes())} for path in d.glob("biy-*.zip")})
    for path in d.glob("biy-*.zip"): path.unlink()
    write("publication-receipt.json",{"canonical":p["baseline_commit"],"run":pub["publication_run"],"success":True,"cache_validation":wr["cache_validation"],"publication_zip_sha256":pub["publication_zip_sha256"],"parent_source_blob":par["source_blob"]})

elif sys.argv[1]=="prebuild":
    hist=json.loads((d/"parent-history-receipt.json").read_text())
    req(hist["canonical"]==p["baseline_commit"] and hist["actual_archive_checked"] is True,"history missing")
    ml=Path(".lake/packages/mathlib")
    req(git("-C",str(ml),"rev-parse","HEAD")==cfg["mathlib_api"]["commit"],"mathlib commit")
    for n,b in cfg["mathlib_api"]["files"].items():
        req(git("-C",str(ml),"hash-object",n)==b,"mathlib API "+n)
    req(not Path("codeai_candidates").exists(),"candidate already materialized")
    cmd=cfg["explicit_build"]["command"]
    req(cmd==["lake","build"]+["+"+n for n in p["imports"]],"explicit import targets")
    o=Path(".lake/build/lib/lean")/(p["imports"][0].replace(".","/")+".olean")
    before=o.read_bytes()
    req(H(before)==par["parent_olean_sha256"],"restored published parent olean exact hash")
    probe=d/"BIYBeforePrebuild.lean"; probe.write_text("import "+p["imports"][0]+"\n"+"".join("#print axioms "+n+"\n" for n in par["declarations"]))
    with (d/"parent-before-prebuild.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    pre=(d/"parent-before-prebuild.log").read_text()
    req(clean(pre) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",pre) and axioms(pre)==expected and o.read_bytes()==before,"published parent axiom inventory")
    with (d/"canonical-dependency-prebuild.log").open("w") as f:
        subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,check=True,timeout=10800)
    log=(d/"canonical-dependency-prebuild.log").read_bytes()
    req(b"Build completed successfully" in log and not Path("codeai_candidates").exists(),"prebuild incomplete")
    req(git("rev-parse","HEAD:MGAP4D")==p["baseline_mgap4d_tree"] and git("hash-object",str(parent))==par["source_blob"],"canonical math tree/parent changed")
    subprocess.run(["git","diff","--exit-code"],check=True)
    after=o.read_bytes()
    with (d/"parent-after-prebuild.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    post=(d/"parent-after-prebuild.log").read_text()
    req(clean(post) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",post) and axioms(post)==expected and o.read_bytes()==after,"fresh parent axiom inventory")
    write("biy-parent-reobservation.json",{"canonical":p["baseline_commit"],"source_blob":par["source_blob"],"actual_archive_checked":True,"fresh_new_root_axioms":True,"axioms":expected,"before_olean_sha256":H(before),"after_olean_sha256":H(after),"olean_equality_required":False})
    write("canonical-dependency-prebuild.json",{"canonical":p["baseline_commit"],"completed":True,"candidate_evaluated":False,"command":cmd,"log_sha256":H(log)})
    support=cfg["support_declarations"]
    probe2=d/"BIZSupport.lean"
    probe2.write_text("".join("import "+m+"\n" for m in p["imports"])+"".join("#print axioms "+n+"\n" for n in support))
    with (d/"biz-support.log").open("w") as f:
        subprocess.run(["lake","env","lean",str(probe2)],stdout=f,stderr=subprocess.STDOUT,check=True,timeout=900)
    s=(d/"biz-support.log").read_text()
    sa={n:sorted(x.strip() for x in a.split(",") if x.strip()) for n,a in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s) if n in support}
    req(clean(s) and not re.search(r"(?m)^\S+:\d+:\d+: warning:",s) and sa=={n:par["expected_axioms"] for n in support},"fresh support axiom inventory")
    write("biz-support-reobservation.json",{"canonical":p["baseline_commit"],"axioms":sa,"candidate_evaluated":False})
else:
    raise RuntimeError("unknown stage")

