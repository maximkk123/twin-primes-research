function gcd(a,b){while(b){let r=a%b;a=b;b=r;}return a;}
function factors(n){let z=[];for(let p=3;p*p<=n;p+=2){if(n%p==0){z.push(p);while(n%p==0)n/=p;}}if(n>1)z.push(n);return z;}
function check(M,hop,dbg=false) {
 let P=factors(M),hist={},rare=0,rmax=0,mom=0,minstep=M,run=[],ct=0;
 for(let T=0;T<M;T+=hop){
    let t=T,C=T,a=M,d,r=0,T0=T,word=[];
    while(r<10000){
        let s=M+1;
        for(let p of P) if(C%p===1||C%p===p-1) s=Math.min(s,a%p);
        if(s===M+1)break;
        a-=s;t=(t+s)%M;
        d=gcd(a,gcd(t-1,M)*gcd(t+1,M));
        if(d<3)throw [M,T,t,C,a,d];
        word.push(d);a-=d;r++;t=(t+1)%M;C=(C+M+1-d)%M;
        if(!a){ct++;a=M;word.push(0)}
    }
    if(r>=10000)return ['cycle',M,T]
    if(r>rmax)rmax=r;
    let q=0;
    for(let d of word)if(!d)q++;
    if(q>mom){mom=q;run=[T,word];}
    if(q>1)rare++;
    if(q){let j=word.indexOf(0);if(j>=0&&j+1<word.length){
        let pair=[word[0],word[j-1],word[j+1]].join('|');
        hist[pair]=(hist[pair]||0)+1;
    }}
 }
 return [M,Math.floor(M/hop),ct,rare,mom,run,rmax,Object.keys(hist).length,...(dbg?[hist]:[])];
}
for(let m of [1155,15015,45045,255255,255255*19,3*3*5*5*7*7*11*13,3*3*3*5*5*7*11*13*17,3*5*7*11*13*17*19*23]){
 console.log(JSON.stringify(check(m,Math.floor(m/500000)||1,m===1155||m===15015)));
}
