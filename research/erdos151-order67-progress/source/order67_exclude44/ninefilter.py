from proof import *
from link9 import L,combinations
def sub(a,M):
    return tuple(sorted(tuple(sorted(len(a[j]&M) for j in a[i]&M)) for i in M))
D={n:{sub(a,set(m)) for a in L if len(a)==n and max(map(len,a))<=4 for k in range(n+1) for m in combinations(range(n),k)} for n in (8,9)}
def good(a):
    return all(sub(a,h) in D[8]|D[9] for h in a)
if __name__=='__main__':

    for l in open(sys.argv[1]):
        t,*w=map(int,l.split());a=graph(t)
        if all(any(sub(a,h) in D[n] for n in range(8+w[i],10)) for i,h in enumerate(a)):
            print(t,*w)
