'use strict';
// Use the pinned official restore-only entry point and its normal cache version.
// Keep each child's outputs private; only report confirmed primary-key hits.
const fs = require('node:fs');
const path = require('node:path');
const cp = require('node:child_process');
const os = require('node:os');
const pin = 'caa296126883cff596d87d8935842f9db880ef25';
function exact(output, key) {
  const values = new Map();
  const lines = output.trim().split(/\r?\n/);
  for (let i = 0; i < lines.length; i++) {
    if (!lines[i]) continue;
    const m = /^(cache-hit|cache-primary-key|cache-matched-key)(?:<<(.+)|=(.*))$/.exec(lines[i]);
    if (!m || values.has(m[1])) return false;
    if (m[2]) {
      if (lines[i+2] !== m[2]) return false;
      values.set(m[1], lines[i+1]);
      i += 2;
    } else values.set(m[1], m[3]);
  }
  return values.get('cache-hit') === 'true' &&
    values.get('cache-matched-key') === key && values.get('cache-primary-key') === key;
}
function targets(env) {
  const t = env.INPUT_TOOLCHAIN, d = env.INPUT_DEPS, b = env.INPUT_BASE;
  if (![t,d].every(x => /^[a-f0-9]{64}$/.test(x)) || !/^[a-f0-9]{40}$/.test(b) ||
      env.RUNNER_OS !== 'Linux') throw Error('unsupported cache binding');
  return [
    ['elan', '~/.elan', 'Linux-elan-'+t],
    ['deps', '.lake/packages', 'Linux-lean-fast-deps-v1-'+d],
    ['project', '.lake/build', 'Linux-lean-fast-project-v1-'+d+'-base-'+b]
  ];
}
async function main() {
  const repo = path.resolve('_lean_restore_pinned');
  const tip = cp.execFileSync('git',['-C',repo,'rev-parse','HEAD'],{encoding:'utf8'}).trim();
  if (tip !== pin) throw Error('cache action revision mismatch');
  const entry = path.join(repo,'dist/restore-only/index.js');
  cp.execFileSync('git',['-C',repo,'diff','--exit-code','HEAD','--','dist/restore-only']);
  const temp = fs.mkdtempSync(path.join(process.env.RUNNER_TEMP || os.tmpdir(),'restore-'));
  const start = Date.now();
  const results = await Promise.allSettled(targets(process.env).map(async ([id,dir,key]) => {
    const file = path.join(temp,id);
    fs.writeFileSync(file,'',{flag:'wx'});
    const env = {...process.env, INPUT_PATH:dir, INPUT_KEY:key, GITHUB_OUTPUT:file,
      'INPUT_RESTORE-KEYS':'', 'INPUT_LOOKUP-ONLY':'false', 'INPUT_FAIL-ON-CACHE-MISS':'false',
      'INPUT_ENABLECROSSOSARCHIVE':'false'};
    const code = await new Promise((resolve,reject) => {
      const p = cp.spawn(process.execPath,[entry],{env,stdio:'inherit'});
      p.on('error',reject);
      p.on('close',resolve);
    });
    const hit = code === 0 && exact(fs.readFileSync(file,'utf8'),key);
    console.log('RESTORE_RESULT',id,hit,Date.now()-start);
    fs.appendFileSync(process.env.GITHUB_OUTPUT,id+'='+hit+'\n');
  }));
  for (const r of results) if (r.status === 'rejected') console.warn('Cache unavailable: use fallback');
}
module.exports = {exact,targets};
if (require.main === module) main().catch(e=>{console.warn('Use standard cache restore:',e.message);process.exitCode=1;});
