function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function run(w){
 let M=1;for(let i=3;i<=w;i+=2)M*=i/gcd(i,M);
 let r=new Int32Array(w+1).fill(0),mx=0,pos=0;
 for(let i=1;i<=M+mx/2+2*w;i++){
    let C=2*i, h=0;
    for(let d=3;d<=w;d+=2){
        if(((C%d)**2-1)%d===0){
            let j=i-(d-1)/2;
            let v=d-1+(j>=0?r[j%(w+1)]:0);
            if(v>h)h=v;
        }
    }
    r[i%(w+1)]=h;
    if(h>mx){mx=h;pos=C;}
    if(mx>2*M+1000){console.log('cycle',w,M,mx,pos);return;}
 }
 console.log(w,M,mx,pos);
}
for(let w=3;w<=19;w+=2)run(w)
