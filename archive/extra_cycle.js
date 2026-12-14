"use strict";
// Superseded draft. Early pruning can discard admissible branches.
// Do not use this program as a certificate. See ../experiments/check_levels_fast.js.
// Proposed stronger finite obstruction: projected cycles must be extendable
// in both directions. Level gaps and partly known earlier congruences.
function check(x,...y){if(!x)throw Error(JSON.stringify(y));}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function odd(n){while(!(n%2))n/=2;return n;}
function divisors(x){
 const l=[];
 for(let i=1;i*i<=x;i+=2){
    if(x%i===0){l.push(i);if(x>i*i)l.push(x/i);}
 }
 return l.sort((a,b)=>a-b);
}
function analyze(K,T,backN=0,mode=1,details=false){
 const base=Math.floor(K/2)+1;
 const C=Array.from({length:T+3},()=>[]);
 const E=new Uint32Array(T+3), W=new Uint32Array(T+3);
 const B=Array.from({length:T+3},(_,i)=>i<2?0:odd((i-1)*(i+1)));
 const D=B.map(divisors);
 const peers=B.map((b,t)=>{
    let a=[];
    for(let i=t-1;i>=2;i--){let d=gcd(B[i],b);if(d>1)a.push(i,d);}
    return a;
 });
 const hmax=K-2;
 const arr=new Int32Array(2*K+20);
 const mul=new Uint32Array(T+3), n1=new Uint32Array(T+3);
 mul[1]=1;
 const cand=new Set();
 const H=new Float64Array(T+3);
 let end=0,raw=0,kept=0,slopes=0,anchor=0,bcnt=0,fin=0,live=0,last,peak;
 function subsetZ(len,x,y,extra=-1,extra1=-1){
    const step=x-y,twice=2*x;
    // Maintain ordered Z. Check the span before exhausting all insertions.
    let d=0;
    for(let i=2;i<len+(extra<0?0:2)+(extra1<0?0:1);i++){
        const z=i<len?x*i-y*W[i]:i===len?x+y*extra:i===len+1?y*(extra+1): -x+y*(extra+1+extra1);
        let k=d-1;
        while(k>=0&&arr[k]>z)k--;
        if(k>=0&&arr[k]===z)continue;
        if(d>=hmax)return 0;
        for(let l=d;l>k+1;l--)arr[l]=arr[l-1];
        arr[k+1]=z;d++;
        if(arr[d-1]-arr[0]>(hmax-1)*step)return 0;
    }
    let missing=0,rr=0,chain=0;
    for(let i=0;i<d;i++){
       if(i)missing+=Math.floor((arr[i]-arr[i-1]-1)/step);
       if(d+missing>hmax)return 0;
       let res=true;
       for(let j=i-1;j>=0;j--){
         const dif=arr[i]-arr[j];
         if(dif===twice)chain++;
         if(dif%twice===0){res=false;break}
       }
       if(res)rr++;
       if(d+missing+rr>K)return 0;
    }
    let j=2*d-chain;
    if(j>K)return 0;
    if(missing>0){
      // Every internal gap of U=Z union (Z+2x) not exceeding the
      // separation of the two layers must be filled too.
      let a=0,b=0,w=-1,v=0;
      const lo=arr[0]+twice,hi=arr[d-1];
      while(a<d||b<d){
        let t;
        if(b===d||(a<d&&arr[a]<arr[b]+twice)){t=arr[a++];}
        else t=arr[b++]+twice;
        if(w>=0&&t>v&&(t<=hi||v>=lo))j+=Math.floor((t-v-1)/step);
        if(j>K)return 0;
        w++;v=t;
      }
    }
    // Return actual size, not the lower bound with missing points.
    return 2*d-chain;
 }
 function prior(len,x,y,lim,both){
   const zmax=Math.min(Math.floor(1+(K-2)*(x/y-1)+1e-8),Math.floor(x/y+lim/y+1e-8));
   const b0=mul[len-2];
   if(b0>zmax)return false;
   test:for(let u=b0;u<=zmax;u+=2*b0){
     for(let i=len-2;i>=2;i--){
       let h=gcd(u,E[i]);
       if(gcd(E[i],W[i]+u)!==h||gcd(gcd(B[i],u),W[i])!==h)continue test;
     }
     if(!subsetZ(len,x,y,u))continue;
     if(!both)return true;
     const max2=Math.floor(1+(K-2)*(x/y-1)+1e-8);
     test2:for(let v=1;v<=max2;v+=2){
       if(gcd(v,u)!=1||gcd(u,v+1)!=1)continue;
       for(let i=len-2;i>=2;i--){
         const w=W[i]+u+1,h=gcd(v,E[i]);
         if(gcd(E[i],w+v)!==h||gcd(gcd(B[i],v),w)!==h)continue test2;
       }
       if(subsetZ(len,x,y,u,v))return true;
     }
   }
   return false;
 }
 function add(len,x,y,out){
    slopes++;
    if(2*y/gcd(2*y,x-y)>hmax)return;
    const s=subsetZ(len,x,y);
    if(!s)return;
    anchor++;
    if(mode>0&&len>=backN){
        // z1 <= z2+(K-3)*(x-y); equivalent to e1 <= mu+(K-3)*(mu-1).
        bcnt++;
        if(!prior(len,x,y,(K-3)*(x-y),mode>=2))return;
    }
    fin++;
    out.push(x,y,s);
 }
 function first(len,out){
    cand.clear();
    for(let j=3;j<len;j++){
      for(let i=2;i<j;i++){
        const a=W[j]-W[i];
        for(let b=j-i-2;b<=j-i+2;b+=2){
          if(b<=0||a<2*b)continue;
          const g=gcd(a,b),x=a/g,y=b/g,w=x*(T+10)+y;
          if(cand.has(w))continue;
          cand.add(w);
          add(len,x,y,out);
        }
      }
    }
 }
 function update(last,old,out){
   const k=last-1;
   for(let j=0;j<old.length;j+=3){
      const x=old[j],y=old[j+1];
      if((W[k]-W[k-1])-1>(hmax*(x/y-1)+1e-8))continue;
      let s=old[j+2],z0=false,z1=false;
      for(let i=k-1;i>=2;i--){
         let a=x*(k-i)-y*(W[k]-W[i]);
         if(a===0){z0=z1=true;break;}
         if(a===2*x)z0=true;
         if(a===-2*x)z1=true;
         if(z0&&z1)break;
      }
      if(s+2-z0-z1>K)continue;
      add(last,x,y,out);
   }
 }
 function visit(t){
   if(t>T){live++;return;}
   let wt=W[t],opts=D[t],ps=peers[t];
   trial:for(let j=0;j<opts.length;j++){
      let d=opts[j];
      for(let i=0;i<ps.length;i+=2){
        const q=ps[i],g=ps[i+1],y=E[q],a=wt-W[q];
        const e=gcd(d,g),f=gcd(y,g),h=gcd(e,f);
        if(gcd(e,a)!==h||gcd(f,a)!==h)continue trial;
      }
      raw++;H[t]++;end=Math.max(t,end);
      E[t]=d;W[t+1]=wt+d;
      const du=gcd(d,wt),mul0=mul[t-1];
      mul[t]=Math.min(100000000,mul0/gcd(du,mul0)*du);
      if(t>=base){
        const out=C[t];out.length=0;
        if(t===base)first(t+2,out);
        else update(t+2,C[t-1],out);
        if(!out.length)continue;
      }
      kept++;
      if(details&&(!peak||peak[0]<t))peak=[t,Array.from(E.slice(2,t+1)),C[t].slice()];
      visit(t+1);
      if(live)return;
   }
 }
 check(4<=K&&K<=40&&T<=800&&base<=T);
 visit(2);
 if(details)console.log(JSON.stringify({peak,H:Array.from(H.slice(2,end+1))}));
 return {K,T,backN,mode,end,raw,kept,slopes,anchor,bcnt,fin,live};
}
let start=Date.now();
console.log(analyze(...process.argv.slice(2).map(Number)));
console.log('time',(Date.now()-start)/1000);
