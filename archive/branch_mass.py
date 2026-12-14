def run(s=50,top=10,Q=200,Z=2600,V=10**54,end=22):
    import time
    import math
    cap=(Q*Z+999)//1000
    d={0:[V]+[0]*cap}
    total=0
    for i in range(1,end+1):
        a,b=((636*s+99)//100 if i%2 else (536*s+99)//100),top*s
        e={}
        u=[0]*(cap+1)
        k=0
        for j in range((44*s+9)//10,b):
            while k<=j+s-1:
                if k in d:u=list(map(int.__add__,u,d[k]))
                k+=1
            if j<5*s and i%2:
                total+=u[cap]//(j+1)
            if j>=a:
                v=j+1
                score= Q*(2*s*v+s*s)//(2*v*v)
                P=[0]*score+[w//v for w in u[:cap-score]]+[sum(u[cap-score:])//v]
                e[j]=P
        if i%2 and i>=13:print(i,total,total/V)
        d=e
    return total
if __name__=='__main__':run()
