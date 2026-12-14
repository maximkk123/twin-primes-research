from math import isqrt,prod
def ps(n):
    v=[True]*(n+1)
    for i in range(2,isqrt(n)+1):
        if v[i]:v[i*i::i]=[False]*((n-i*i)//i+1)
    return [i for i in range(3,n+1,2) if v[i]]
def bound(p):
    # 9 windows of (p+6) positions
    U=1
    while U*p<=9*(p+6):U*=p
    return max(2*p+24,2*(U+1))
def pairs():
    sl=ps(5000)
    for p in sl:
        if p>330:break
        for q in sl:
            if q>bound(p):break
            if q>p:
                extras= not (p>=11 and p*p>7*q+5)
                rs=[r for r in sl if q<r<=7*q+3 and p*p<=22*r+3]
                if rs or extras:
                    yield p,q,rs,extras
if __name__=="__main__":
    d=list(pairs())
    print([(p,bound(p)) for p in ps(31)])
    print(len(d),sum(len(rs) for p,q,rs,e in d),sum(int(e) for p,q,rs,e in d))
    print(d[-2:])
    print(max(r for p,q,rs,e in d for r in rs))
