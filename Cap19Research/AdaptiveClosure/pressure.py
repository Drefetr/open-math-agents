"""Additional price cuts and the difference between a host and a terminal profile."""
from fractions import Fraction as Q
from erosion import score, expense
from profile_check import read, slacks
import copy

def load_credit(prof):
    (C,n,q,beta,tight),s,k,weights = read(prof)
    host=[(row,m) for row,m in weights if len(row)==5 and row[0]]
    return 2*max((k+1)*z-sum(m*max(0,z-i[3]) for i,m in host)
                 for z in range(C+1))

def untouched(prof, weighted=False):
    (C,n,q,beta,tight),s,k,weights=read(prof)
    D=slacks(prof)[9]
    test=[]
    for r in range(1,C-7):
        X=[(i,m) for i,m in weights if len(i)==5 and i[0] and score(C,i)>=r]
        def credit(i): return (score(C,i)-r+3)//3 if weighted else 1
        count=sum(m*credit(i) for i,m in X)
        if not count: continue
        t=max(i for i in range(k+1) if expense(C,q,beta,s,k,r,i)<=D)
        if t==k: continue
        # Lambda >= -8, with breakpoints a-(w-8)+credit. Each is at most C.
        rhs=min(D+(8+z)*t+sum(m*max(0,i[3]-i[4]+8+credit(i)-z) for i,m in X)
                for z in range(-8,C+2))
        if count>rhs: test.append((r,t+1,count,rhs))
    return test

def adjust(prof):
    """Move untagged degrees up one, covering the entire bare clipping family."""
    p = copy.deepcopy(prof)
    H = load_credit(p)
    for i in range(len(p["weights"])):
        row,value = p["weights"][i]
        if len(row)==2 and not row[0] and Q(value)>H and H:
            p["weights"][i][1]=str(Q(value)-H)
            p["weights"].append([[0,row[1]+1],str(H)])
            return p
    if H: raise ValueError('need a larger untagged bucket')
    return p

def extended(prof):
    base=slacks(prof)
    # With r+t>=0 and signed r the second slack must exceed the first by
    # the clipped bare credit. This condition subsumes every threshold.
    H=load_credit(prof)
    return (base[6],base[7]-base[6]-H,base[8],H)
