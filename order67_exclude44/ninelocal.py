from ninepost import *
import leaflink as ll, subprocess
def rows(a):
    defs=[{sub(b,set(range(n))-h-{i}) for b in L if len(b)==n and max(map(len,b))<=4 for i,h in enumerate(b)} for n in (8,9)]
    for d in range(3,7):
        for T in combinations(range(13),d):
            M=frozenset(T)
            if any(a[i]&a[j]&M for i in M for j in M&a[i]):continue
            g=sub(a,M)
            for k in (0,1):
                if g in defs[k]:yield M,k,7+k-d
def check(t,y,x,w,F,exe):
    a=extend(t,y,x)
    r=list(rows(a))
    w=w+[0,0]
    for j,h in enumerate(a):
        if sub(a,h) not in D[8]:w[j]=1
    opt={}
    def centers(a,r,i):
        if i not in opt:
            data=''.join(f'{t} {y} {x} {i} {sum(1<<j for j in M)}\n' for M in {M for M,k,p in r if i in M and len(a[i]&M)<=3})
            out=subprocess.run([exe],text=True,stdout=subprocess.PIPE,input=data,check=True)
            opt[i]=[{j for j in range(13) if m>>j&1} for _,m in (map(int,l.split()) for l in out.stdout.splitlines())]
        return [frozenset(M) for M in opt[i]]
    ll.centers=centers
    for i in sorted(range(11),key=lambda i:-len(a[i])):
        if len(a[i])<5:continue
        for k in range(w[i],2):
            w[i]=k
            if len(a[i])>6+k:continue
            if ll.possible(a,w,r,i,F):break
        else:return False
    return True
if __name__=='__main__':
    p=Path(sys.argv[1])
    forced={t:q for t,_,*q in (map(int,l.split()) for l in open(p/'forced'))}
    W={t:w for t,*w in (map(int,l.split()) for l in open(p/'ninefil'))}
    for l in open(p/sys.argv[3]).readlines()[int(sys.argv[2])::6]:
        t,y,x=map(int,l.split())
        if check(t,y,x,W[t],forced[t],p/'dir9'):print(t,y,x,flush=True)
