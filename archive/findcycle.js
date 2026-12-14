function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function factors(n){let z=[];for(let p=3;p*p<=n;p+=2){if(n%p==0){z.push(p);while(n%p==0)n/=p;}}if(n>1)z.push(n);return z;}
function cyc(M, partial=0){
 let pr=factors(M);
 let total=0,mx=0,worst=0,mdrop=0,big=0;
 for(let a=0;a<M;a+=(partial||1)){
   let t=0,C=a,r=0,d,drop=0;
   while(true){
     let g=M+1;
     for(let p of pr){
       let v=C%p;
       if(v===1||v===p-1)g=Math.min(g,(C-t+M)%p);
     }
     if(g===M+1)break;
     t=(t+g)%M;
     d=gcd(gcd((C-t+M),M),t*t-1+M);
     if(d<2)throw 1;
     C=(M+C+1-d)%M;t=(t+1)%M;r++;drop+=d-1;
     if(r>50000){return ['CYCLE?',M,a,r,t,C];}
   }
   if(r>mx){worst=a;mx=r;}if(drop>mdrop){mdrop=drop;big=a;}total+=r;
 }
 return [M,mx,worst,mdrop,big,total];
}
let max=0;
for(let m=3;m<=5501;m+=2){
 let r=cyc(m);
 if(r[0]==='CYCLE?'){console.log(r);break;}
 if(r[1]>max){max=r[1];console.log(r);}
}
for(let m of [3*5*7*11*13,3*5*7*11*13*17,3*5*7*11*13*17*19,3*3*5*5*7*7*11*13,3*3*3*5*5*7*11*13*17]){
 console.log(cyc(m,Math.floor(m/500000)||1));
}
