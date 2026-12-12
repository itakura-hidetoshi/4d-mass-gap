#!/usr/bin/env python3
"""Replay exact BAK Sandbox, independent delta, publication, and prior actual evidence."""
import hashlib, io, json, os, re, shutil, subprocess, sys, tempfile
import urllib.request, urllib.error, zipfile
from pathlib import Path, PurePosixPath

pack = json.loads(Path(os.environ['PACK']).read_text())
cfg = pack['codeai_repair']; parent = cfg['parent_sandbox']; ci = cfg['baseline_ci']
rt = json.loads(os.environ['BAK_CACHE_RECEIPT'])
assert all(rt[k] == ci[k] for k in ('run_id', 'head_sha', 'job_id', 'conclusion', 'publication'))
pubpin = parent['publication']
assert rt['artifact_id'] == pubpin['artifact'] and rt['artifact_bytes'] == pubpin['bytes']
assert rt['artifact_digest'] == 'sha256:' + pubpin['digest']
assert rt['published_receipt_sha256'] == pubpin['published_sha256']
assert rt['verified_receipt_sha256'] == pubpin['verified_sha256']
out = Path(os.environ['RUNNER_TEMP']) / 'warm-evidence'; out.mkdir(parents=True, exist_ok=True)
root = os.environ['GITHUB_API_URL'] + '/repos/' + os.environ['GITHUB_REPOSITORY']
headers = {'Authorization': 'Bearer ' + os.environ['GH_TOKEN'], 'Accept': 'application/vnd.github+json'}
standard = {'Classical.choice', 'Quot.sound', 'propext'}
def read(path):
    with urllib.request.urlopen(urllib.request.Request(root + path, headers=headers), timeout=30) as res:
        return json.load(res)
def sha(raw): return hashlib.sha256(raw).hexdigest()
def blob(raw): return hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()
def j(z, name): return json.loads(z.read(name))
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl): return None
def archive(pin, run_id, head):
    aid = pin['artifact']; size = pin['bytes']; digest = pin['digest']
    assert type(aid) is int and type(size) is int and size > 0 and re.fullmatch(r'[0-9a-f]{64}', digest)
    art = read('/actions/artifacts/' + str(aid))
    assert art['size_in_bytes'] == size and art['digest'] == 'sha256:' + digest and not art['expired']
    assert art['workflow_run']['id'] == run_id and art['workflow_run']['head_sha'] == head
    request = urllib.request.Request(root + '/actions/artifacts/' + str(aid) + '/zip', headers=headers)
    try:
        urllib.request.build_opener(NoRedirect()).open(request, timeout=30)
        raise RuntimeError('expected archive redirect')
    except urllib.error.HTTPError as e:
        assert e.code in (301, 302, 303, 307, 308)
        location = e.headers['Location']
    assert location.startswith('https://')
    with urllib.request.urlopen(location, timeout=60) as res: raw = res.read(size + 1)
    assert len(raw) == size and sha(raw) == digest
    z = zipfile.ZipFile(io.BytesIO(raw)); names = z.namelist()
    assert z.testzip() is None and len(names) == len(set(names))
    assert all(not PurePosixPath(n).is_absolute() and '..' not in PurePosixPath(n).parts for n in names)
    return z
def success(run_id, job_id, head):
    run = read('/actions/runs/' + str(run_id))
    assert run['id'] == run_id and run['head_sha'] == head
    assert run['status'] == 'completed' and run['conclusion'] == 'success'
    job = read('/actions/jobs/' + str(job_id))
    assert job['run_id'] == run_id and job['id'] == job_id
    assert job['status'] == 'completed' and job['conclusion'] == 'success'
    return job
def raw_axioms(text):
    pairs = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text, re.S)
    assert len(pairs) == parent['declaration_count'] and len({name for name, _ in pairs}) == len(pairs)
    return {name: sorted(x.strip() for x in axioms.split(',') if x.strip()) for name, axioms in pairs}

sjob = success(parent['run'], parent['job'], parent['head'])
ijob = success(ci['independent_run'], ci['independent_job'], ci['formal_head'])
success(ci['run_id'], ci['job_id'], ci['head_sha'])
assert sjob['runner_id'] == parent['runner_id'] and ijob['runner_id'] == ci['independent_runner_id']
assert sjob['runner_id'] != ijob['runner_id']
with archive(parent['full_original'], parent['run'], parent['head']) as full, archive(parent, parent['run'], parent['head']) as compact:
    assert sha(compact.read('full-evidence-index.json')) == parent['index_sha256']
    rows = j(compact, 'full-evidence-index.json')
    assert len(rows) == parent['evidence_file_count'] and len({row['path'] for row in rows}) == len(rows)
    assert set(full.namelist()) == {row['path'] for row in rows}
    assert set(compact.namelist()) == set(full.namelist()) | {'full-evidence-index.json'}
    for row in rows:
        raw = full.read(row['path'])
        assert row['included'] and len(raw) == row['bytes'] and sha(raw) == row['sha256']
        assert compact.read(row['path']) == raw
    assert full.read('fixed-head.txt').decode().strip() == parent['head']
    oldpack = full.read('fixed-pack.json'); assert blob(oldpack) == parent['historical_pack_blob']
    source = full.read('GREEN/BAK.lean'); assert source == full.read('BAK/BAKR2A0/Candidate.lean')
    assert blob(source) == parent['source_blob'] and sha(source) == parent['source_sha256']
    assert source == Path(pack['imports'][0].replace('.', '/') + '.lean').read_bytes()
    decl = json.loads(oldpack)['groups'][0]['declarations']
    assert len(decl) == parent['declaration_count']
    assert re.findall(r'(?m)^#print axioms (\S+)\s*$', source.decode()) == decl
    green = j(full, 'GREEN/receipt.json'); candidate = j(full, 'BAK/BAKR2A0/receipt.json')
    assert sha(full.read('GREEN/receipt.json')) == parent['receipt_sha256']
    assert sha(full.read('BAK/BAKR2A0/receipt.json')) == parent['candidate_receipt_sha256']
    assert green['gate_order'] == ['real_lean_mcp', 'direct_lean', 'output']
    assert candidate['gate_order'] == ['real_lean_mcp', 'direct_lean']
    assert {k:v for k,v in green.items() if k != 'gate_order'} == {k:v for k,v in candidate.items() if k != 'gate_order'}
    for record in (green, candidate):
        assert record['mcp_gate'] == record['direct_gate'] == 'SUCCESS'
        assert record['status'] == 'DIRECT_AND_REAL_MCP_SUCCESS_CANDIDATE_ONLY'
        assert record['source_head'] == parent['head'] and record['sha256'] == sha(source) and record['blob'] == blob(source)
        assert record['complete'] and record['exit_code'] == 0 and record['mcp_called'] and record['direct_called']
        assert not record['mcp_diagnostics'] and not record['direct_diagnostics']
        assert all(record[k] is False for k in ('independent_ci_success', 'source_promoted', 'memory_promoted'))
    ax = {}
    for label in ('full-source-evaluation.json', 'direct-full-source-evaluation.json'):
        cov = j(full, 'BAK/BAKR2A0/' + label)
        assert cov['complete'] and cov['terminal'] and cov['source_sha256'] == sha(source)
        assert cov['accounted_declarations'] == len(decl) and not cov['all_diagnostics']
        assert cov['observed_scope'] == [1, parent['source_lines']]
        assert [row['name'] for row in cov['rows']] == decl
        assert all(row['status'] == 'AXIOM_OBSERVED_STANDARD_ONLY' and not row['diagnostics'] for row in cov['rows'])
        current = {row['name']: row['axioms'] for row in cov['rows']}
        assert all(set(value) == standard for value in current.values())
        if ax: assert current == ax
        ax = current
    observations = sorted(n for n in full.namelist() if n.startswith('BAK/BAKR2A0/mcp-observation-'))
    assert observations
    obs0 = j(full, observations[-1])['result']; obs = obs0['structuredContent']['result']
    assert json.loads(obs0['content'][0]['text']) == obs
    assert obs['success'] and not obs['partial'] and not obs['timed_out']
    assert not obs['failed_dependencies'] and not obs['still_elaborating_lines']
    assert not any(item['severity'] in ('error', 'warning') for item in obs['items'])
    assert raw_axioms('\n'.join(item['message'] for item in obs['items'])) == ax
    direct = full.read('BAK/BAKR2A0/direct.log')
    assert sha(direct) == green['direct_log_sha256'] and raw_axioms(direct.decode()) == ax
    assert not re.search(r'(?:warning|error):|sorryAx', direct.decode())
    with archive(parent['independent_delta'], ci['independent_run'], ci['formal_head']) as delta:
        assert sha(delta.read('receipt.json')) == parent['independent_receipt_sha256']
        independent = j(delta, 'receipt.json')
        assert independent['audit'] == ax and independent['head'] == ci['formal_head']
        assert independent['test_merge'] == ci['test_merge'] and independent['base'] == parent['canonical_parent']
        assert independent['pr'] == ci['formal_pr'] and independent['run_id'] == ci['independent_run']
        assert independent['binding']['tree'] == cfg['baseline_tree']
        assert independent['binding']['math_tree'] == pack['baseline_mgap4d_tree']
        assert independent['binding']['root_lean'] == pack['baseline_blobs']['MGAP4D.lean']
        assert independent['binding']['pins'] == {p:pack['baseline_blobs'][p] for p in ('lean-toolchain','lakefile.lean','lake-manifest.json')}
        assert independent['leaves'] == [pack['imports'][0].replace('.', '/') + '.lean']
        assert len(independent['files']) == 8
        assert set(delta.namelist()) == {'receipt.json'} | {'delta/' + f['path'] for f in independent['files']}
        for f in independent['files']:
            raw = delta.read('delta/' + f['path']); assert len(raw) == f['size'] and sha(raw) == f['sha256']
        raw = delta.read('delta/lib/lean/' + pack['imports'][0].replace('.', '/') + '.olean')
        assert len(raw) == ci['expected_olean_bytes'] and sha(raw) == ci['expected_olean_sha256']
    with archive(parent['independent_log'], ci['independent_run'], ci['formal_head']) as logs:
        assert logs.namelist() == ['lean-fast.log']
        rawlog = logs.read('lean-fast.log'); assert sha(rawlog) == parent['independent_log_sha256']
        log = re.sub(r'\x1b\[[0-9;]*m', '', rawlog.decode())
        assert re.search(r'Build completed successfully \([0-9]+ jobs\)', log)
        target = re.escape(pack['imports'][0].replace('.', '/') + '.lean')
        assert not re.search(r'(?:warning|error):\s*' + target + r':|' + target + r':[^\n]*:\s*(?:warning|error):', log)
        for name, axioms in ax.items():
            matches = re.findall(r"'" + re.escape(name) + r"' depends on axioms: \[([^\]]*)\]", log)
            assert len(matches) == 1 and sorted(x.strip() for x in matches[0].split(',')) == axioms
    with archive(pubpin, ci['run_id'], ci['head_sha']) as pub:
        assert set(pub.namelist()) == {'verified-receipt.json', 'published-receipt.json'}
        assert sha(pub.read('verified-receipt.json')) == pubpin['verified_sha256']
        assert sha(pub.read('published-receipt.json')) == pubpin['published_sha256']
        verified = j(pub, 'verified-receipt.json'); published = j(pub, 'published-receipt.json')
        assert all(published[k] == v for k,v in verified.items())
        assert all(verified[k] == v for k,v in independent.items())
        assert published['cache_validation'] == 'exact_no_build_imports_success'
        assert published['merged_commit'] == pack['baseline_commit']
        assert published['artifact_digest'] == ci['independent_digest'] and published['artifact_id'] == ci['independent_artifact']
    commit = read('/git/commits/' + pack['baseline_commit'])
    assert commit['tree']['sha'] == cfg['baseline_tree']
    assert [p['sha'] for p in commit['parents']] == [parent['canonical_parent'], ci['formal_head']]
    test = read('/git/commits/' + ci['test_merge']); assert test['tree']['sha'] == cfg['baseline_tree']
    assert [p['sha'] for p in test['parents']] == [parent['canonical_parent'], ci['formal_head']]
    history_path = Path('diagnostics/pz37bak/codeai-r2-yoshida-refresh-entropy-cross-term-v1')
    hist = (Path('_bak_history') / history_path).resolve()
    assert not history_path.exists()
    assert (hist / 'pack-r2.json').read_bytes() == oldpack
    assert blob((hist / 'audit_parent.py').read_bytes()) == parent['historical_audit_blob']
    assert blob((hist / 'audit_r1_failure.py').read_bytes()) == parent['historical_failure_audit_blob']
    history_path.parent.mkdir(parents=True, exist_ok=True); shutil.copytree(hist, history_path)
    oldrt = j(full, 'baseline-cache-receipt.json')['runtime']
    assert len(parent['historical_receipts']) == 43
    with tempfile.TemporaryDirectory(prefix='bak-history-', dir=os.environ['RUNNER_TEMP']) as td:
        temp = Path(td); oldpackpath = temp / 'fixed-pack.json'; oldpackpath.write_bytes(oldpack)
        env = {**os.environ, 'PACK': str(oldpackpath), 'RUNNER_TEMP': td, 'BAJ_CACHE_RECEIPT': json.dumps(oldrt)}
        subprocess.run([sys.executable, str(history_path / 'audit_parent.py')], env=env, check=True, timeout=2200)
        subprocess.run([sys.executable, str(history_path / 'audit_r1_failure.py')], env=env, check=True, timeout=600)
        for name, digest in parent['historical_receipts'].items():
            raw = (temp / 'warm-evidence' / name).read_bytes()
            assert sha(raw) == digest and raw == full.read(name), name
            (out / name).write_bytes(raw)
    receipt = {'canonical': pack['baseline_commit'], 'source_blob': blob(source), 'source_sha256': sha(source),
               'sandbox_digest': parent['digest'], 'independent_digest': ci['independent_digest'],
               'axiom_count': len(ax), 'parent_axioms': ax, 'verified_files': len(independent['files']),
               'full_index_verified': len(rows), 'compact_files_verified': len(rows),
               'historical_actual_archives_rechecked': True, 'historical_receipts': parent['historical_receipts'],
               'full_original_repeated_in_output': False, 'separate_runner_verified': True,
               'sandbox_runner_id': sjob['runner_id'], 'independent_runner_id': ijob['runner_id']}
    (out / 'bak-parent-replay.json').write_text(json.dumps(receipt, sort_keys=True, indent=2) + '\n')
    print('BAK_PARENT_AND_EXACT_HISTORICAL_AUDIT_REPLAY_SUCCESS', json.dumps(receipt, sort_keys=True), flush=True)
