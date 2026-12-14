def run(s=50,top=11,Q=200,Z=2310,V=10**54,end=22,L=440,H=620,verbose=True):
    cap=(Q*Z+999)//1000
    d={0:[V]+[0]*cap}
    total=0
    for i in range(1,end+1):
        a,b=((636*s+99)//100 if i%2 else (536*s+99)//100),top*s
        e={}
        u=[0]*(cap+1)
        k=0
        for j in range((L*s+99)//100,b):
            while k<=j+s-1:
                if k in d:u=list(map(int.__add__,u,d[k]))
                k+=1
            v=j+1
            score= Q*(12*s*v**3+6*s*s*v*v+4*s**3*v+3*s**4)//(12*v**4)
            if j<H*s//100 and i%2:
                total+=sum(u[cap-score:])//v
            if j>=a:
                P=[0]*score+[w//v for w in u[:cap-score]]+[sum(u[cap-score:])//v]
                e[j]=P
        if verbose and i%2 and i>=13:print(i,total,total/V)
        d=e
    return total
if __name__=='__main__':run()
