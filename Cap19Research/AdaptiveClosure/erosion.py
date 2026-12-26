"""Paper cut for score maximisation along the particular adaptive walk."""
from profile_check import read, slacks

def score(C,row):
    L,z,b,a,w=row
    return 3*(w-8)+2*b-2*(C-8) if L else 0

def expense(C,q,beta,s,k,r,t):
    """Minimum extra energy for a prefix of length t with e >= r."""
    gap = s-q-k
    return 2*r*t-r*min(t,gap//11)-max(0,r-(beta-8))*min(t,gap//(q-1))

def violations(prof):
    (C,n,q,beta,tight),s,k,weights=read(prof)
    D=slacks(prof)[9]
    cuts=[]
    for r in range(1,C-7):
        t=max(i for i in range(k+1) if expense(C,q,beta,s,k,r,i)<=D)
        if t==k: continue
        initial=sum(x*max(0,score(C,row)-r+1)
                    for row,x in weights if len(row)==5 and row[0])
        allowed=3*D+(24+2*(C-8-r))*t if t else 0
        if initial>allowed:
            cuts.append((initial-allowed,r,t,initial,allowed))
    return sorted(cuts,reverse=True)
