"use strict";
const max=Number(process.argv[2]||1200), lim=Number(process.argv[3]||0);
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function backward(n){
 let t=n, x=n*n-1,s=new Set([x]);t++;
 let mx=0,steps=0;
 while(t>2&&s.size) {
    t-=1;let r=new Set(),B=t*t-1;
    steps+=s.size;
    for(let a of s){
       let g=gcd(a,B);
       if(g===1){
         if(gcd(a+1,B)===1) r.add(a+1);
         continue
       }
       while(g%2===0)g/=2;
       for(let d=1;d*d<=g;d+=2)if(g%d===0){
          if(gcd(a+d,B)===d) r.add(a+d);
          let f=g/d;
          if(f!==d && gcd(a+f,B)===f)r.add(a+f);
       }
    }
    s=r;mx=Math.max(mx,r.size);
    if(lim&&steps>lim)break;
 }
 return [n,t,s.size,mx,steps,...s.size&&s.size<12?[...s]:[]];
}
let nh=0,worst=[0],md=[0],sst=0;
for(let n=2;n<=max;n++){
 let v=backward(n);
 if(v[2]){
    nh++; if(nh<15||nh%100===0)console.log("achieved",v)
 }
 if(v[4]>(worst[4]||0))worst=v;
 if(v[0]-v[1]>(md[0]-md[1]||0))md=v;
 sst+=v[4];
 if(n%2000===0)console.log({n,nh,worst,md,sst})
}
console.log({max,nh,worst,md,sst})
