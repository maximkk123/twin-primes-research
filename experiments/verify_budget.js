/*
 * Finite calculation for Part F. Only Node.js is required.
 * node verify_budget.js          all rows of the table
 * node verify_budget.js 9 15     selected thresholds
 *
 * Compute the maximum contribution of d <= w over a period of centers.
 * The result bounds the contribution on every genuine path from above.
 * The enumeration includes all genuine transitions and some extra ones.
 */
'use strict';
const assert = require('node:assert/strict');

const m = 315;
const limit = 21;
const longTile = (limit + 1) / 2;
const rows = new Map([
    // Threshold, period, maximum contribution in half units, lower bound on remainder.
    [9,  [315,      201,      106]],
    [11, [3465,     2720,     735]],
    [13, [45045,    37388,    7645]],
    [15, [45045,    38512,    6519]],
    [17, [765765,   709274,   56475]],
    [19, [14549535, 13864583, 684934]],
    [21, [14549535, 13951313, 598202]],
]);

function gcd(x,y) {
    x = Math.abs(x);
    y = Math.abs(y);
    while (y) [x, y] = [y, x % y];
    return x;
}
function mod(x,q) { return ((x % q) + q) % q; }
function leastPrime(d) {
    for (let p = 2; p <= d; p++) if (d % p === 0) return p;
    throw new Error('d must exceed one');
}
function period(w) {
    let v = 1;
    for (let d=3; d<=w; d+=2) v = v / gcd(v,d) * d;
    return v;
}

 // For v = gcd(C^2 - 1,m) and d we store a sequence of groups.
 // Each group contains the input residue a, the number of choices and
 // the residues a' at the next center. The wait in unit steps is j.
function prepare(v,d) {
    const data = [];
    const need = gcd(d,m);
    const bound = leastPrime(d);
    for (let a=0; a<m; a++) {
        const next = [];
        for (let j=0; j<bound; j++) {
            const seen = gcd(v,a-j);
            if (seen === need) next.push(mod(a-j-d,m));
            // No further wait is possible after the first small prime match.
            if (seen > 1) break;
        }
        if (next.length) data.push(a,next.length,...next);
    }
    return Int32Array.from(data);
}

 // Independent direct enumeration of all 315 x 315 cells at w = 9.
 // This uses no transition table, circular buffer or running maximum.
function directNine() {
    const M = period(9);
    const table = Array.from({length: M+1}, () => new Int32Array(m));
    for (let i=1; i<=M; i++) {
        const C = 2*i;
        const B = C*C-1;
        let reset = 0;
        for (let k=0; k<=i-longTile; k++)
            for (const z of table[k]) reset = Math.max(reset,z);
        for (let a=0; a<m; a++) {
            let ans = reset;
            for (let d=3; d<=limit && (d-1)/2<=i; d+=2) {
                if (B % gcd(d,M) !== 0) continue;
                let h = (d-1)/2;
                for (let j=0; j<leastPrime(d); j++) {
                    let allowed = true;
                    for (let u=0; u<j; u++)
                        if (gcd(gcd(a-u,m),B) !== 1) { allowed = false; break; }
                    if (!allowed || gcd(gcd(a-j,m),B) !== gcd(d,m)) continue;
                    const child = table[i-h][mod(a-j-d,m)];
                    ans = Math.max(ans,child+(d<=9 ? h : 0));
                }
            }
            table[i][a] = ans;
        }
    }
    return table;
}

function compute(w) {
    const M = period(w);
    assert.equal(M % m,0);
    const transitions = [];
    const common = [];
    for (let v=1; v<=m; v++) if (m % v === 0) {
        transitions[v] = [];
        for (let d=3; d<=limit; d+=2) {
            transitions[v][d] = prepare(v,d);
            common[d] = gcd(d,M);
        }
    }
    const audit = w === 9 ? directNine() : null;
    // All offsets are at most 11. Overwrite rows after 12 steps.
    const size = longTile+1;
    const table = new Int32Array(size*m);
    const maxima = new Int32Array(size);
    let reset = 0, best = 0;
    for (let i=1; i<=M; i++) {
        if (i>=longTile)
            reset = Math.max(reset,maxima[(i-longTile)%size]);
        const off = (i%size)*m;
        table.fill(reset,off,off+m);
        const c = 2*i;
        const reduced = c % m;
        const v = gcd(reduced*reduced-1,m);
        const lists = transitions[v];
        let high = reset;
        for (let d=3; d<=limit; d+=2) {
            const h = (d-1)/2;
            if (i<h) break;
            const r = c % common[d];
            if ((r*r-1) % common[d] !== 0) continue;
            const data = lists[d];
            const base = ((i-h)%size)*m;
            const add = d<=w ? h : 0;
            for (let u=0; u<data.length;) {
                const cell = off+data[u++];
                const count = data[u++];
                let child = 0;
                for (let j=0; j<count; j++)
                    child = Math.max(child,table[base+data[u++]]);
                const score = child+add;
                if (score>table[cell]) {
                    table[cell] = score;
                    high = Math.max(high,score);
                }
            }
        }
        maxima[i%size] = high;
        best = Math.max(best,high);
        if (audit) assert.deepEqual(table.subarray(off,off+m),audit[i]);
    }
    const left = M-best-(w-1); // The two truncated ends.
    assert.deepEqual([M,best,left],rows.get(w));
    return {w,M,best,left};
}

const requested = process.argv.slice(2).map(Number);
const selection = requested.length ? requested : [...rows.keys()];
for (const w of selection) {
    assert(rows.has(w),'Unknown threshold');
    console.log(compute(w));
}
console.log('OK');
