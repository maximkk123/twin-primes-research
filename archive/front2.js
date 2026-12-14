"use strict";
const max=Number(process.argv[2]||2000000), first=2, B=Number(process.argv[3]||5000);
const spf=new Uint32Array(max+4);
for(let p=2;p<spf.length;p++)if(spf[p]===0){
    spf[p]=p;for(let a=p*p;a<spf.length;a+=p) if(!spf[a])spf[a]=p;
}
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function lag(c,x,g){
  let y=spf[c],r;
  if (y===c) return g;
  do{
    r=x%y;if(r<g){g=r;if(!g)return 0;}
    do{c/=y;}while(c%y===0);
    y=spf[c];
  }while(c>1)
  return g;
}
let mc=new Float64Array(B+2).fill(Infinity), ma=new Float64Array(B+2),tot=0;
let minH=new Float64Array(B+2).fill(Infinity), mhx=new Float64Array(B+2);
for(let A=2;A<=max;A+=2){
 let t=first,x=A,c=t+x,j=0;
 while(x>0 && t<=B) {
   if(spf[c-1]===c-1 && spf[c+1]===c+1)break;
   let b=lag(c-1,x,x);
   if(b)b=lag(c+1,x,b);
   x-=b;t+=b;
   if(!x)throw Error('dead');
   if(t>B)t=B+1;
   if(c<mc[t]){mc[t]=c;ma[t]=A}
   if(t>B)break;
   let d=gcd(x,t*t-1);
   if(d<3 || d%2===0)throw Error('gcd');
   if(x/d<minH[t]){minH[t]=x/d;mhx[t]=x;}
   j++;c=c+1-d;t++;x-=d;
 }
}
let mxR=0, mr=0;
for(let t=B;t>=2;t--){
 if(mc[t+1]<mc[t]){mc[t]=mc[t+1];ma[t]=ma[t+1]}
 if (t<35 || t%100===0|| t<=100&&mc[t]!==mc[t+1]|| minH[t]<=5) console.log(t,mc[t]-t,ma[t],((mc[t]-t)/t/t).toFixed(4),minH[t],mhx[t])
 if(t>100 && t/(mc[t]-t)>mxR){mxR=t/(mc[t]-t);mr=t}
}
console.log('worst from 101',mr,mxR)
