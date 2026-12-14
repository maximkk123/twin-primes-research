'use strict'
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function run(w,m){
 let M=1;for(let i=3;i<=w;i+=2)M*=i/gcd(i,M);
 let r=new Int32Array((w+1)*m).fill(0),mx=0,pos=0;
 let first=0,lo=0,u=(w+1)/2,prev=0;
 let tables=new Map(),ld=new Int32Array(w+1);
 for(let d=3;d<=w;d+=2){for(let p=3;p<=d;p+=2)if(d%p===0){ld[d]=p;break;}}
 function load(v,d){
  const u=gcd(d,m);
  let p=[];
  for(let a=0;a<m;a++){
   let l=[];
   for(let j=0;j<ld[d];j++){
       let gg=gcd(v,a-j+m*30);
       if(gg===u){l.push((a-j-d+30*m)%m);}
       if(gg>1)break;
   }
   if(l.length)p.push(a,l.length,...l);
  }
  return new Int32Array(p);
 }
 for(let x=1;x<=m;x++)if(m%x===0)
 for(let d=3;d<=w;d+=2)tables.set((w+1)*x+d,load(x,d));
 let maxima=new Int32Array(w+1);
 let start=Date.now();
 for(let i=1;i<=M;i++){
    let C=2*i;
    let j=i-u;
    if(j>=0)lo=Math.max(lo,maxima[j%(w+1)]);
    let pos0=i%(w+1)*m;
    r.fill(lo,pos0,pos0+m);
    let vr=C%m;
    let v=gcd(m,vr*vr-1+m);
    let hi=lo;
    for(let d=3;d<=w;d+=2){
        let s=C%d;
        if((s*s-1)%d!==0||i<(d-1)/2)continue;
        let l=tables.get((w+1)*v+d);
        let len=(d-1)/2;
        let pre=(i-len)%(w+1)*m;
        for(let i0=0;i0<l.length;){
            let t=pos0+l[i0++];let n=l[i0++];let best=0;
            for(let k=0;k<n;k++)best=Math.max(best,r[pre+l[i0++]]);
            if(r[t]<best+len){
                r[t]=best+len;
                if(r[t]>hi)hi=r[t];
            }
        }
    }
    maxima[i%(w+1)]=hi;
    if(hi>mx){mx=hi;pos=C;}
 }
 console.log({w,m,M,mx,pos,rest:M-mx-(w-1),fraction:(M-mx-(w-1))/M,constant:M/(M-mx-(w-1)),seconds:(Date.now()-start)/1000});
}
if(process.argv[2])run(Number(process.argv[2]),Number(process.argv[3]));
else for(let w of [5,7,9,11,13,15,17,19]) for(let m of (w>=15?[1,3,15,105]:w>=7?[1,15,105]:[1,15]))run(w,m)
