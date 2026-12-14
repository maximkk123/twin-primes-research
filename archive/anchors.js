'use strict'
function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function run(M,full=false,skip=1) {
 let p=[],r=M;
 for(let q=3;q*q<=r;q+=2)if(r%q==0){
   p.push(q);while(r%q==0)r/=q;
 }
 if(r>1)p.push(r);
 let worst=0,ws=0,w0=0,w1=0,w2=0,s2=0,bad=0,b3=0,B=0,ratio=0,dd=0,ddx=0;
 for(let s=0;s<M;s+=skip){
  let y=0,d,c=s,a=0,w;
  while(true){
    let g=M;
    for(let i=0;i<p.length;i++){
      let q=p[i],q0=c%q;
      if(q0==1||q0==q-1)g=Math.min(g,(q-y%q)%q);
    }
    if(g===M)break;
    y+=g; d=gcd(gcd((c*c-1),M),y);
    if(a===0)w=d;
    if(d===M) {if(a)B++;break;}
    if(w>1&&y>=M&&a>0)bad++;
    y+=d;a++;c=(c+1+M-d)%M;
    if(a>5000)return {cycle:true,M,s,y,a};
  }
  if(a===0)continue;
  if(y>worst){worst=y;ws=s;w0=w;w1=a;}
  if(y>=M){b3++;}
  if(y>=2*M){w2=y;s2=s;}
  if((y-w)/M>ratio){ratio=(y-w)/M;dd=s;ddx=w;}
 }
 return {M,worst,ws,w0,w1,bad,b3,w2,s2,ratio,dd,ddx,B};
}
function word(M,s,lim=2*M){
 let c=s,y=0,t=s,a=0,w=[];
 while(y<lim){
  if(gcd(M,c*c-1)==1)break;
  let d=gcd(y,gcd(M,t*t-1));
  if(d>1)w.push([t,y,d,c]);
  y+=d;t++;c+=1-d;
 }
 console.log({M,s,y,t,c,w});
}
if(process.argv[2]==='word')word(+process.argv[3],+process.argv[4])
else{
let u=0,v=0,w=0,k=0,z=0;
for(let m=3;m<=+(process.argv[2]||5001);m+=2){
 let f=run(m);
 if(f.cycle){console.log(f);break;}
 if(f.b3>0){z++;if(z<24)console.log(f);}
 if(f.worst/m>u||f.ratio>v){
  if(m>100||f.worst/m>1)console.log('record',f);
  u=Math.max(u,f.worst/m);v=Math.max(v,f.ratio);
 }
 if(f.w2||f.B){console.log('!!',f);break;}
}
console.log({u,v,z})
for(let m of [45045,15015,255255,765765,3*3*5*5*7*7*11*13,4849845]){
 console.log(run(m,false,Math.floor(m/300000)||1))
}
}
