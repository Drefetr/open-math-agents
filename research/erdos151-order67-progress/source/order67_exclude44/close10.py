from tenlocal import *
import subprocess
def close(t,ext,w,F,exe):
    a=graph(t)
    a.append({j for j in range(11) if ext>>j&1})
    for j in a[11]:a[j].add(11)
    @lru_cache(None)
    def get(i):
        masks=centers(a,r,i)
        data=''.join(f'{t} {ext} 0 {i} {sum(1<<j for j in M)}\n' for M in masks)
        out=subprocess.run([exe],text=True,stdout=subprocess.PIPE,input=data,check=True)
        return [frozenset(j for j in range(12) if m>>j&1) for _,m in (map(int,l.split()) for l in out.stdout.splitlines())]
    ll.centers=lambda a,r,i:get(i)
    while max(w)<=2 and viable(a,w):
        r=[(M,k,p) for M,k,p in ll.rows(a,w) if 11 not in M or all(not a[j]&a[11]&M for j in a[11]&M)]
        for i in sorted(range(11),key=lambda i:8+w[i]-len(a[i])):
            if not ll.possible(a,w,r,i,F,20000):
                w[i]+=1;break
        else:return True
    return False
if __name__=='__main__':
    folder=Path(sys.argv[1])
    forced={t:q for t,_,*q in (map(int,l.split()) for l in open(folder/'forced'))}
    for l in open(folder/sys.argv[3]).readlines()[int(sys.argv[2])::6]:
        t,m,*w=map(int,l.split())
        if close(t,m,w,forced[t],folder/'dir9'):print(t,m,*w,flush=True)
