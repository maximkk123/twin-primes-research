"use strict";
// Search over symmetric words modulo an unknown odd modulus.
// See the accompanying manuscript for the precise scope.
function assert(x,...info){if(!x)throw Error(JSON.stringify(info));}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function odd(n){while(n%2===0)n/=2;return n;}
function divisors(x){
 const l=[];
 for(let i=1;i*i<=x;i+=2){
    if(x%i===0){l.push(i);if(x>i*i)l.push(x/i);}
 }
 return l.sort((a,b)=>a-b);
}
function analyze(K,T,st=0,mod=1,part=0,detail=false){
 const base=st||Math.floor(K/2)+1;
 assert(K>=6&&K<=40&&T<=800&&base>=Math.floor(K/2)+1&&base<=40&&base<T);
 const n=2*T+1,O=T,L=O+2,R=O+base;
 const B=Array.from({length:n},(_,i)=>Math.abs(i-O)===1?0:odd(Math.abs((i-O)**2-1)));
 const D=B.map(divisors), order=[];
 for(let i=L;i<=R;i++)order.push(i);
 for(let i=L-1;i>=O-base;i--)order.push(i);
 for(let j=base+1;j<=T;j++)order.push(O+j,O-j);
 assert(order.length===n);
 const W=new Float64Array(n+1),E=new Float64Array(n);
 const peers=order.map((i,k)=>{
   const a=[];
   for(let j=k-1;j>=0;j--){
     const u=order[j],g=gcd(B[i],B[u]);
     if(g!==1)a.push(u,g);
   }
   return a;
 });
 const un=new Float64Array(K+3);
 const distinct=new Set(), H=new Float64Array(n+1);
 let seed=0,roots=0,tried=0,raw=0,kept=0,stop=0,live=0,peak;
 function insert(s,z){
   for(let i=0;i<s;i++)if(un[i]===z)return s;
   un[s]=z;
   return s+1;
 }
 function compatible(k,w,d){
   const ps=peers[k];
   for(let j=0;j<ps.length;j+=2){
     const u=ps[j],g=ps[j+1];
     const h=gcd(g,Math.abs(w-W[u]));
     const f=E[u],a=gcd(d,f);
     if(gcd(d,h)!==a||gcd(f,h)!==a)return false;
   }
   return true;
 }
 function go(k,x,y,s,low,hi,span,cap){
    if(k===n){live++;return;}
    const i=order[k],pos=i>=L;
    const special=B[i]===0;
    const ds=D[i],limit=special?Math.floor((cap+1)/2):ds.length;
    const t=i-O+(pos?1:0);
    const oldW=pos?W[i]:W[i+1];
const step=1;
    for(let j=0;j<limit;j++){
       const d=special?step*(2*j+1):ds[j];if(d>cap)break;
       const nw=pos?oldW+d:oldW-d;
       const z=x*t-y*nw;
       tried++;
       if(z<hi-span||z>low+span)continue;
       let u=insert(s,z);if(u>K)continue;
       u=insert(u,z+2*x);if(u>K)continue;
       raw++;
       if(!compatible(k,pos?oldW:nw,d))continue;
       E[i]=d;W[i+(pos?1:0)]=nw;
       kept++;H[k]++;
       if(k+1>stop){
         stop=k+1;
         if(detail)peak={k,x,y,s:u,word:order.slice(0,k+1).map(z=>E[z])};
       }
       go(k+1,x,y,u,Math.min(low,z),Math.max(hi,z),span,cap);
       if(live)return;
    }
 }
 function slopes(){
   if(seed++%mod!==part)return;
   distinct.clear();
   for(let j=L+1;j<=R+1;j++){
      for(let i=L;i<j;i++){
        const a=W[j]-W[i];
        slope:for(let b=j-i-2;b<=j-i+2;b+=2){
          if(b<=0||a<2*b)continue;
          const g=gcd(a,b),x=a/g,y=b/g;
          const key=x*100+y;if(distinct.has(key))continue;
          distinct.add(key);
          if(2*y/gcd(2*y,x-y)>K-2)continue;
          let low=x*2,hi=low,s=0;
          const span=(K-3)*(x-y),cap=1+Math.floor((K-2)*(x-y)/y);
          for(let q=L;q<=R+1;q++){
             const z=x*(q-O)-y*W[q];
             low=Math.min(low,z);hi=Math.max(hi,z);
             if(hi-low>span)continue slope;
             s=insert(s,z);if(s>K)continue slope;
             s=insert(s,z+2*x);if(s>K)continue slope;
          }
          roots++;
          go(base-1,x,y,s,low,hi,span,cap);
          if(live)return;
        }
      }
   }
 }
 function init(k){
   if(k===base-1){slopes();return;}
   const i=order[k];
   for(let d of D[i]){
      if(!compatible(k,W[i],d))continue;
      W[i+1]=W[i]+d;E[i]=d;
      init(k+1);
      if(live)return;
   }
 }
 init(0);
 if(detail)console.log(JSON.stringify({peak,H:Array.from(H.slice(0,stop))}));
 return {K,T,base,mod,part,seed,roots,tried,raw,kept,stop,live};
}
const start=Date.now();
console.log(analyze(...process.argv.slice(2).map(Number)));
console.log('time',(Date.now()-start)/1000);
