"use strict";
// The path in the finite model runs at clock values t = 2, ..., T modulo M.
// Test common divisors for every pair. The input K bounds either the number
// of levels or the number of polynomials. Surviving paths need not
// correspond to actual cycles.
function requireTrue(b, ...args) {
  if (!b) throw new Error(JSON.stringify(args));
}
function gcd(a,b) {while(b){let c=a%b;a=b;b=c}return a}
function divs(B) {
  const d=[];
  for(let i=1;i*i<=B;i+=2)if(B%i===0){d.push(i);if(i*i<B)d.push(B/i)}
  return d.sort((a,b)=>a-b);
}
function analyze(K,T,usePair=true,details=false) {
  const B=[],D=[],peers=[],W=[0,0,0],E=[0,0],candidates=[],hist=[];
  const base=(usePair ? Math.floor(K/2)+1 : K+1);
  let live=0,visited=0,raw=0,end=0,maxW=0,peak=null;
  const stamp=new Set(), zs=new Set();
  for(let j=0;j<=T+2;j++){candidates.push([]);hist.push(0)}
  for(let t=2;t<=T;t++){
    let b=(t-1)*(t+1);while(b%2===0)b/=2;
    B[t]=b;D[t]=divs(b);
    const list=[];
    for(let i=t-1;i>=2;i--){const g=gcd(B[i],b);if(g>1)list.push(i,g)}
    peers[t]=list;
  }
  function possibleInitial(last,out){
    stamp.clear();
    for(let j=3;j<=last;j++)for(let i=2;i<j;i++){
      const n=W[j]-W[i];
      for(let d=Math.max(1,j-i-(usePair?2:0));d<=j-i+(usePair?2:0);d++){
        if((d-j+i)%2!==0 || n<2*d)continue;
        const g=gcd(n,d),x=n/g,y=d/g,key=x*(T+10)+y;
        if(stamp.has(key))continue;
        stamp.add(key);zs.clear();
        for(let l=2;l<=last&&zs.size<=K;l++){
          const v=x*l-y*W[l];zs.add(v);if(usePair)zs.add(v+2*x);
        }
        if(zs.size<=K)out.push(x,y,zs.size);
      }
    }
  }
  function filter(last,old,out) {
    for(let a=0;a<old.length;a+=3){
      const x=old[a],y=old[a+1];
      let z=old[a+2],same=false,lo=false,hi=false;
      for(let i=last-1;i>=2;i--){
        const v=x*(last-i)-y*(W[last]-W[i]);
        if(v===0){same=true;break}
        if(usePair){
          if(v===2*x)lo=true;
          if(v===-2*x)hi=true;
          if(lo&&hi)break;
        }
      }
      if(!same)z+=(lo?0:1)+(usePair&&!hi?1:0);
      if(z<=K)out.push(x,y,z);
    }
  }
  function explore(t){
    if(t>T){live++;return}
    const list=peers[t], wt=W[t], opts=D[t];
    next: for(let j=0;j<opts.length;j++){
      const d=opts[j];
      for(let i=0;i<list.length;i+=2){
        const q=list[i],g=list[i+1],y=E[q],a=wt-W[q];
        const e=gcd(d,g),f=gcd(y,g),h=gcd(e,f);
        if(gcd(e,a)!==h||gcd(f,a)!==h)continue next;
      }
      raw++;hist[t]++;end=Math.max(t,end);
      E[t]=d;W[t+1]=wt+d;maxW=Math.max(maxW,wt+d);
      if(t>=base) {
        const out=candidates[t];out.length=0;
        if(t===base)possibleInitial(t+1,out);
        else filter(t+1,candidates[t-1],out);
        if(!out.length)continue;
      }
      visited++;
      if(details&&(!peak||peak[0]<t))peak=[t,E.slice(2,t+1),candidates[t].slice()];
      explore(t+1);
      if(live)return;
    }
  }
  requireTrue(T<=800 && K<=40 && K>=3 && base<=T,K,T);
  explore(2);
  if(details)console.log(JSON.stringify({hist:hist.slice(2,end+1),peak}));
  return {K,T,usePair,end,raw,visited,maxW,live};
}

const args=process.argv.slice(2);
requireTrue(args.length===0||(args.length===1&&args[0]==='--full'), "node check_cycles.js [--full]");
function check(k,t,paired,clock,raw,kept,high) {
  const x=analyze(k,t,paired);
  console.log(x);
  requireTrue(x.live===0&&x.end===clock&&x.raw===raw&&x.visited===kept&&x.maxW===high,x);
}
// Quick cross-check against the separate enumeration in check_cycle_crt.py.
check(8,360,false,56,18534,10806,2437);
check(14,360,false,167,10179822,6007279,25415);
check(16,360,true,136,1972360,1096270,13327);
if(args.length){
  // Full test for J<=22. The three lines above only cover smaller cases.
  check(22,360,true,354,394488219,217324778,122125);
  console.log('OK: all J<=22 excluded on 2..360');
}else{
  console.log('OK: quick tests only. Use --full for J<=22.');
}
