"use strict";
// Node.js.  node check_endpoints.js    or    node check_endpoints.js --full
// Exact backward test. P ranges over all even centres with a composite neighbour.
// No bound on a step is imposed apart from arithmetic and the canonical envelope.
const full=process.argv.includes("--full"), N=full?200000:8000;
if(process.argv.slice(2).some(x=>x!=="--full"))throw Error("use --full or omit");
const assert=require("node:assert/strict");
const spf=new Int32Array(N+2);
for(let p=2;p<=N+1;p++)if(spf[p]===0){
    spf[p]=p;
    for(let i=p*p;i<=N+1;i+=p) if(!spf[i])spf[i]=p;
}
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function oddDivisors(t,g){
    // g divides (t-1)(t+1); all primes needed are <= N+1.
    const out=[1];let r=g;
    if(g===1)return out;
    while(r%2===0)r/=2;
    if(r===1)return out;
    for(let i of [t-1,t+1]){
        while(i>1){
            const p=spf[i];while(i%p===0)i/=p;
            if(r%p===0){
                let L=out.length,d=1;
                while(r%p===0){
                    r/=p;d*=p;
                    for(let j=0;j<L;j++)out.push(out[j]*d);
                }
                if(r===1)return out;
            }
        }
    }
    throw Error("incomplete factorization");
}
function checkForward({P,t,a}){
    for(let i=t;i<P;i++){
        assert(a>0 && a<=i*(i-2));
        assert((a+i)%2===0);
        a-=gcd(a,i*i-1);
    }
    assert.equal(a,0);
}
assert(Number.isSafeInteger(2*(N+1)**2));
let depth=0,steps=0,count=0,peak=0,deepest,relative={P:1,t:1},frac=Array(10).fill(0);
for(let P=4;P<=N; P+=2){
    if(spf[P-1]===P-1 && spf[P+1]===P+1)continue;
    count++;let s=new Set([0]), t;
    for(t=P-1;t>=3;t--){
        const B=t*t-1, cap=t*(t-2);
        const ns=new Set();
        for(const a of s){
            steps++;
            const g=gcd(a,B);
            if(g===1){if(a+1<=cap && gcd(a+1,B)===1)ns.add(a+1);}
            else for(const f of oddDivisors(t,g)){
                if(a+f<=cap && gcd(a/f+1,B/f)===1)ns.add(a+f);
            }
        }
        if(!ns.size)break;
        if(ns.has(cap))throw Error("Canonical trajectory to bad centre: n="+(t-1)+" P="+P);
        const a=ns.values().next().value;
        if(t*relative.P<relative.t*P)relative={P,t,a};
        if(ns.size>peak)peak=ns.size;
        if(P-t>depth){depth=P-t;deepest={P,t,a};}
        s=ns;
    }
    frac[Math.floor(10*(P-t-1)/P)]++;
}
assert(Number.isSafeInteger(steps));
checkForward(deepest);checkForward(relative);
console.log({N,count,steps,peak,depth,deepest,relative,frac});
assert.equal(count,full?97839:3824);
assert.equal(depth,full?36487:1244);
if(full){
    assert.equal(steps,485882503);
    assert.deepEqual(frac,[97702,98,23,9,4,2,1,0,0,0]);
}
console.log("OK. Finite check only.");
