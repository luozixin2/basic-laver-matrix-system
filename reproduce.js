'use strict';
const assert = require('node:assert/strict');
const { parse, trace } = require('./BLMS-v0.3.ne-rewritten.js');

const input = 'I040[0][1][2][0^3][2][0^4][3][1^3][2][0^17][2][1^2][2][0^26][1^109][2][1^13]';
const source = parse(input);
const { control, result, log } = trace(source, 2);
assert.equal(source.length, 65);
assert.deepEqual(source.at(-1), [26, 26, 20, 19, 1]);
assert.equal(control.p, 4);
assert.equal(result.length, 155);
assert.deepEqual(log.slice(0, 2).map(({ source, head }) => [source, head]), [[4, 65], [5, 66]]);
assert(log.every(({ spill, discard }) => spill === 0 && discard === 0));
assert.equal(result[65][0], result[64][0] + 1); // consecutive preorder nodes: 65 is parent of 66
console.log('IBLP bad-pattern comparison: BLMS v0.3 replay passed.');
