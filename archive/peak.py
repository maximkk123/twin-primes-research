from collecttool import bj
peaks=[]
for n in range(2,4500):
    l=list(bj(n))
    if not l: continue
    e=max(k-S-d+1 for k,d,h,b,S in l)
    if not peaks or peaks[-1][0]<e:
        peaks.append((e,n))
        print(e,n)
        for k,d,h,b,S in l:
            print((k,d,k-S-d+1),end=" ")
            if k-S-d+1==e:break
        print()
