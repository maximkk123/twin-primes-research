"use strict";
// Independent, slower check of all branch counts. Pairwise gcd criterion.
const assert=require("node:assert/strict");
function independent(K,T) {
  const B=Array.from({length:T+1},(_,i)=>i*i-1);
  const W=[0,0,0],E=[0,0];
  const D=B.map(b=>{
    const ds=[];
    for(let d=1;d*d<=b;d++)if(b%d===0){
        if(d%2)ds.push(d);
        if(d*d!==b&&(b/d)%2)ds.push(b/d);
    }
    return ds;
  });
  const a=Math.floor(K/2)+1;
  let seeds=0,roots=0,raw=0,kept=0,end=0,live=0;
  function gcd(a,b){return b===0?a:gcd(b,a%b);}
  function ok(t,d){
    for(let i=2;i<t;i++){
      const delta=W[t]-W[i];
      const u=gcd(E[i],d);
      if(gcd(E[i],gcd(B[t],delta))!==u)return false;
      if(gcd(d,gcd(B[i],delta))!==u)return false;
    }
    return true;
  }
  function test(t,x,y){
    if(2*y/gcd(2*y,x-y)>K-2)return false;
    let u=new Set(),r=new Set(),mi=Infinity,ma=-Infinity;
    for(let i=2;i<=t+1;i++){
      const z=x*i-y*W[i];
      u.add(z- x);u.add(z+x);
      mi=Math.min(mi,z);ma=Math.max(ma,z);
      r.add(((z%(2*x))+2*x)%(2*x));
    }
    return u.size<=K&&ma-mi<=(K-1-Math.max(2,r.size))*(x-y);
  }
  function backtrack(t,x,y){
    if(t>T){live++;return;}
    if(t===a+1&&x===undefined){
      seeds++;
      // All reduced slopes with an equality among the first 2a entries.
      let angles=new Set();
      for(let j=2;j<=a+1;j++)for(let i=2;i<j;i++)
        for(let l of [j-i-2,j-i,j-i+2]){
          let k=W[j]-W[i];
          if(l<=0||k<2*l)continue;
          let g=gcd(k,l);
          angles.add(String(k/g)+','+String(l/g));
        }
      for(let pair of angles){
        let [v,w]=pair.split(',').map(Number);
        if(test(t-1,v,w)){roots++;backtrack(t,v,w);}
      }
      return;
    }
    for(let d of D[t]){
      if(!ok(t,d))continue;
      E[t]=d;W[t+1]=W[t]+d;
      if(x!==undefined){
        if((d-1)*y>(K-2)*(x-y))continue;
        raw++;
        if(!test(t,x,y))continue;
        kept++;end=Math.max(t,end);
      }
      backtrack(t+1,x,y);
    }
  }
  backtrack(2);
  return {K,T,base:a,mod:1,part:0,seeds,roots,raw,kept,end,live};
}
const {enumerate}=require('./check_levels_fast.js');
for(const [K,T] of [[8,80],[10,100],[13,160],[14,170],[16,180]]){
 const a=independent(K,T),b=enumerate(K,T);
 console.log(a);
 assert.deepEqual(a,b);assert.ok(!a.live);
}
console.log("Independent search matches all counts.");
