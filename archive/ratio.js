function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function run(w,block=1){
 let M=1;for(let i=3;i<=w;i+=2)M*=i/gcd(i,M);
 let r=new Int32Array(w+1).fill(0),mx=0,pos=0;
 let first=0,lo=0,u=(w+1)/2,prev=0;
 for(let i=1;i<=M+3*w;i++){
    let C=2*i;
    let j=i-u;
    if(j>=0)lo=Math.max(lo,r[j%(w+1)]);
    let h=block?lo:prev;
    for(let d=3;d<=w;d+=2){
        if(((C%d)**2-1)%d===0){
            let j=i-(d-1)/2;
            let v=(d-1)/2+(j>=0?r[j%(w+1)]:0);
            if(v>h)h=v;
        }
    }
    prev=r[i%(w+1)]=h;
    if(h>mx){mx=h;pos=C;}
    if(i===M)first=[h,(M-h)/M,M/(M-h)];
 }
 console.log(w,M,block,first,mx,pos);
}
for(let w=3;w<=19;w+=2)run(w)
