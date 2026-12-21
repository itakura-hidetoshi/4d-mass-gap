'use strict';
const assert = require('node:assert/strict');
const {exact,targets} = require('./restore.cjs');
const x = 'cache-hit<<end\ntrue\nend\ncache-primary-key=k\ncache-matched-key=k\n';
assert(exact(x,'k'));
for (const y of [x+x, x.replace('true','false'), x.replace('key=k','key=other'),
                 x.replace('matched-key=k','matched-key=other'), '', 'cache-hit=true']) {
  assert(!exact(y,'k'));
}
const env = {INPUT_TOOLCHAIN:'a'.repeat(64),INPUT_DEPS:'b'.repeat(64),
             INPUT_BASE:'c'.repeat(40), RUNNER_OS:'Linux'};
assert.equal(new Set(targets(env).map(t=>t[1])).size,3);
assert.throws(()=>targets({...env,INPUT_BASE:'main'}));
assert.throws(()=>targets({...env,INPUT_DEPS:''}));
