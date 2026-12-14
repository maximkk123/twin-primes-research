"use strict";
const max=Number(process.argv[2]||2000000), first=Number(process.argv[3]||2);
if(max*max>Number.MAX_SAFE_INTEGER-5)throw RangeError('max');
const spf=new Uint32Array(max+first+2);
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
let hits=0, peakj=0,pj,danger=0,peakR=1,r0,small=0,s0,maxdepth=0,example=null;
for(let A=2;A<=max;A+=2){
 let t=first,x=A,c=t+x,j=0;
 while(x>0) {
   if(spf[c-1]===c-1 && spf[c+1]===c+1)break;
   let b=lag(c-1,x,x);
   if(b)b=lag(c+1,x,b);
   x-=b;t+=b;
   if(!x)break;
   let d=gcd(x,t*t-1);
   if(d<3 || d%2===0)throw Error('gcd');
   if(x===d || x===2*d) {
     danger++;
     if(!example || t>example.t || x===d) {example={A,t,x,d,c};console.log('near',example);}
   }
   j++;c=c+1-d;t++;x-=d;
 }
 if(!(spf[c-1]===c-1 && spf[c+1]===c+1)){hits++;if(hits<10)console.log('bad!',{A,c,t,x,j,example});}
 if((A+first)/c>peakR){peakR=(A+first)/c;r0=[A,c];}
 if(j>peakj){peakj=j;pj=A;}
 if(c-A>0)small++;
 if(A%1000000===0)console.log(A,hits,peakj,peakR,danger)
}
console.log({max,first,hits,peakj,pj,peakR,r0,danger,example,small})
