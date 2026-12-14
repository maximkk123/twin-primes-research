"use strict";
// Exact enumeration of a necessary condition on periodic projected paths.
// Node.js, no dependencies. The index t here is the small representative.
function assert(c,...rest){if(!c)throw Error(JSON.stringify(rest))}
function gcd(a,b){while(b){let c=a%b;a=b;b=c}return a;}
function enumerate(K,T,base=0,mod=1,part=0,detail=false){
  if(!base)base=Math.floor(K/2)+1;
  assert(6<=K&&K<=40&&2<=base&&base<=40&&T<=1400&&base<=T);
  assert(base*2>K&&part>=0&&part<mod);
  const W=new Uint32Array(T+3),E=new Uint32Array(T+3);
  const S=T+2;
  const powers=[],div=[],masks=[];
  for(let t=0;t<=T;t++){
    const P=[],ds=[];
    if(t>=2){
      let r=t*t-1;
      while(r%2===0)r/=2;
      for(let d=1;d*d<=r;d+=2){
        if(r%d===0){
          ds.push(d);
          if(d*d<r)ds.push(r/d);
        }
      }
      ds.sort((a,b)=>a-b);
      for(let p=3;p*p<=r;p+=2){
        let q=1;
        while(r%p===0){r/=p;q*=p;P.push(q);}
      }
      if(r>1)P.push(r);
      assert(P.every(q=>q<=t+1)&&P.length<15);
    }
    powers.push(P);div.push(ds);
    masks.push(ds.map(d=>P.reduce((a,p,i)=>a+(d%p===0?1<<i:0),0)));
  }
  // For each odd prime power q that might occur in the word:
  // forced[q]=residue+1 when q is used. Otherwise banned[q*S+r]
  // records how often a previous step with q dividing t*t-1 forbids r.
  const forced=new Uint16Array(S),banned=new Uint16Array(S*S);
  const address=Array.from({length:S},()=>new Uint32Array(32));
  const hist=new Float64Array(S);
  let seeds=0,roots=0,raw=0,kept=0,end=0,live=0,peak;
  let x=0,y=0,span=0,cap=0,step=0,shift=0;
  // The range check keeps both translated level sets in the array below.
  const MaxX=(base+1)**3;
  const present=new Uint8Array((K*2+10)*MaxX);
  const cls=new Uint16Array(2*MaxX);
  const seen=new Set();
  function choice(t){
    const P=powers[t],a=address[t],w=W[t];
    let yes=0,no=0;
    for(let i=0;i<P.length;i++){
      const q=P[i],r=w%q,at=q*S+r;
      a[i]=at;
      if(forced[q]===r+1)yes|=1<<i;
      else if(forced[q]||banned[at])no|=1<<i;
    }
    return yes+no*32768;
  }
  function undo(t,m){
    const P=powers[t],a=address[t];
    for(let i=0;i<P.length;i++){
      const q=P[i];
      if(m>>i&1){
        if(t===first[q])forced[q]=0;
      }else banned[a[i]]--;
    }
  }
  const first=new Uint16Array(S);
  function put(t,m){
    const P=powers[t],a=address[t];
    for(let i=0;i<P.length;i++){
      const q=P[i];
      if(m>>i&1){
        if(!forced[q]){forced[q]=a[i]-q*S+1;first[q]=t;}
      }else banned[a[i]]++;
    }
  }
  function go(t,size,low,hi,res){
    if(t>T){live++;return;}
    const bits=choice(t),yes=bits%32768,no=bits>>15;
    const ds=div[t],ms=masks[t],wt=W[t];
    const v=shift+x*(t+1)-y*wt;
    for(let j=0;j<ds.length;j++){
      const d=ds[j];if(d>cap)break;
      const m=ms[j];
      if((m&yes)!==yes||(m&no))continue;
      raw++;
      const z=v-y*d,zz=z+2*x;
      if(z<hi-span||z>low+span)continue;
      const a=present[z],b=present[zz],newSize=size+2-a-b;
      if(newSize>K)continue;
      const lo=Math.min(low,z),up=Math.max(hi,z);
      const r=z%(2*x),inc=cls[r]?0:1;
      if(up-lo>(K-1-res-inc)*step)continue;
      kept++;hist[t]++;
      E[t]=d;W[t+1]=wt+d;
      if(t>end){end=t;if(detail)peak={x,y,word:Array.from(E.slice(2,t+1))};}
      cls[r]++;
      present[z]=present[zz]=1;
      put(t,m);
      go(t+1,newSize,lo,up,res+inc);
      undo(t,m);
      cls[r]--;
      present[z]=a;present[zz]=b;
      if(live)return;
    }
  }
  function processSeed(){
    if(seeds++%mod!==part)return;
    seen.clear();
    for(let j=3;j<=base+1;j++){
      for(let i=2;i<j;i++){
        const a=W[j]-W[i];
        for(let b=j-i-2;b<=j-i+2;b+=2){
          if(b<=0||a<2*b)continue;
          const g=gcd(a,b);x=a/g;y=b/g;
          const key=x*100+y;if(seen.has(key))continue;
          seen.add(key);
          if(2*y/gcd(2*y,x-y)>K-2)continue;
          assert(x<MaxX);
          step=x-y;shift=K*x;span=(K-3)*step;cap=1+Math.floor((K-2)*step/y);
          let lo=shift+2*x,up=lo,s=0,res=0,k=2;
          for(;k<=base+1;k++){
            const z=shift+x*k-y*W[k];
            lo=Math.min(lo,z);up=Math.max(up,z);
            if(up-lo>span)break;
            s+=2-present[z]-present[z+2*x];
            present[z]=present[z+2*x]=1;
            const r=z%(2*x);if(!cls[r])res++;
            cls[r]++;
          }
          if(k>base+1&&s<=K&&up-lo<=(K-1-res)*step){
            roots++;
            go(base+1,s,lo,up,res);
          }
          for(let l=2;l<k;l++){
            const z=shift+x*l-y*W[l];
            present[z]=present[z+2*x]=cls[z%(2*x)]=0;
          }
          if(live)return;
        }
      }
    }
  }
  function init(t){
    if(t>base){processSeed();return;}
    const bits=choice(t),yes=bits%32768,no=bits>>15;
    const ds=div[t],ms=masks[t];
    for(let j=0;j<ds.length;j++){
      const m=ms[j];
      if((m&yes)!==yes||(m&no))continue;
      put(t,m);
      E[t]=ds[j];W[t+1]=W[t]+ds[j];
      init(t+1);
      undo(t,m);
      if(live)return;
    }
  }
  assert(powers.every(a=>a.length<15)&&T**3<2**32);
  init(2);
  assert(!forced.some(Boolean)&&!banned.some(Boolean));
  if(detail)console.log(JSON.stringify({peak,hist:Array.from(hist.slice(2,end+1))}));
  assert(Number.isSafeInteger(raw));
  return {K,T,base,mod,part,seeds,roots,raw,kept,end,live};
}
module.exports={enumerate};
if(require.main===module){
  const flags=process.argv.slice(2);
  assert(flags.length===0||flags.length===1&&flags[0]==='--full','Run without options or with --full');
  function run(K,T,counters){
    const z=enumerate(K,T);
    console.log(z);
    const a=[z.seeds,z.roots,z.raw,z.kept,z.end];
    assert(z.live===0&&a.every((v,i)=>v===counters[i]),z);
  }
  run(16,180,[47,728,1074023,894720,135]);
  run(20,480,[113,2765,37371074,32116598,265]);
  if(flags.length){
    run(22,510,[336,9144,197021008,170348775,353]);
    run(24,780,[408,14509,1521000780,1331618991,457]);
    run(26,1100,[649,25744,9873873823,8713899853,523]);
    run(28,1360,[709,34799,53902880705,47821373724,584]);
  }
  console.log("OK. Finite cycle test only.");
}
