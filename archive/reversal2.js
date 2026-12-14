"use strict"
const N=+(process.argv[2]||50000), mode=+(process.argv[3]||0);
if(N>1800000 || !Number.isInteger(N)||N<6) throw Error();
let spf=new Int32Array(N+2);
for(let p=2;p<=N+1;p++)if(spf[p]===0){
    spf[p]=p;for(let i=p*p;i<=N+1;i+=p) if(!spf[i])spf[i]=p;
}
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function ds(t,g){
    let out=[1], r=g;
    if(g===1)return out;
    while(r%2===0)r/=2;
    if(r===1)return out;
    for(let i of [t-1,t+1]){
        while(i>1){
            let p=spf[i];while(i%p===0)i/=p;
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
    throw Error();
}
let depth=0,steps=0,count=0,secs=Date.now(),peak=0,mratio=0,mp=0,ma=0,maxfuel=0,root2=0,root3=0,frac=[0,0,0,0,0,0,0,0,0,0], bestScaled=0;
for(let P=4;P<=N; P+=2){
    if(spf[P-1]===P-1 && spf[P+1]===P+1)continue;
    count++;let s=new Set([0]), t;
    for(t=P-1;t>=2;t--){
        let B=t*t-1, cap=t*(t-2);
        let ns=new Set();
        for(let a of s){
            steps++;
            let g=gcd(a,B);
            if(g===1){if((!mode||a+1<=cap)&&gcd(a+1,B)===1)ns.add(a+1);}
            else for(let f of ds(t,g)){
                if(mode && a+f>cap)continue;
                if(gcd(a/f+1,B/f)===1)ns.add(a+f);
            }
        }
        if(!ns.size)break;
        if(!Number.isSafeInteger(ns.values().next().value))throw Error('big');
        if(ns.has(cap))throw Error('canonical '+P+' '+t);
        if(t===3)root3++;
        if(t===2)root2++;
        if((P-t)/P>mratio){
            mratio=(P-t)/P;mp=P;ma=t;
            if(t===2||mratio>0.5||t%100===0)console.log('record',mratio,P,t,ns.size,ns.values().next().value);
        }
        if(ns.size>peak)peak=ns.size;
        if(P-t>depth)depth=P-t;
        s=ns;
    }
    frac[Math.min(9,Math.floor(10*(P-t-1)/P))]++;
    if(P%10000===0)console.log({P,steps,peak,depth,mratio,mp,ma,time:(Date.now()-secs)/1000});
}
console.log({N,mode,count,steps,peak,depth,mratio,mp,ma,root2,root3,frac,time:(Date.now()-secs)/1000});
