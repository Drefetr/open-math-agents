from proof import *
from leaves import cost
def tri(a):
    from itertools import combinations
    for i,j,k in combinations(range(11),3):
        h=a[i]&a[j]&a[k]
        if len(h)>=6 and any(len(h&a[x]&a[y]&a[z])>=3 for x,y,z in combinations(h,3)):return True
    return False
def run(t,path):
    a=graph(t)
    if max(map(len,a))>9 or tri(a):return
    cuts=read(path/str(t))
    M=[m for m in masks(a) if 4<=m.bit_count()<=6]
    if not exact(a,cuts,9)[0]:return
    z=[max(0,len(h)+cost(M,cuts,i)-8) for i,h in enumerate(a)]
    if max(z)<=1:print(t,*z,flush=True)
if __name__=='__main__':
    for l in open(sys.argv[1]).readlines()[int(sys.argv[3])::6]:
        t,*w=map(int,l.split())
        run(t,Path(sys.argv[2]))
