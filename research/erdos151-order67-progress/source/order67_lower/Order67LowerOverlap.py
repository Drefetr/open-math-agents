"""Validate the stronger comparison bounds and run the C++ overlap checks.
Use Python 3 with assertions enabled and a C++17 compiler named g++.
The input catalogue counts are from Goedgebeur and Radziszowski, Table 15.
"""
import gzip
import hashlib
import pathlib
import subprocess
import tempfile
from Order67LowerFloors import improved,propagate,compare
from Order67LowerCatalogue import indep,bits,signature,verify
if not __debug__:
    raise SystemExit("Run with assertions enabled")
HERE=pathlib.Path(__file__).resolve().parent
FILE31=HERE/'Ramseygraphs_3_10_31_e73.g6'
FILE32=HERE/'Ramseygraphs_3_10_32_e81.g6.gz'

def verify31():
    data=FILE31.read_bytes()
    assert hashlib.sha256(data).hexdigest()=='f0f94ba375231e56c36ed3c56460f2bd3e9815e2b8f71100fdf7891f621b087d'
    lines=data.splitlines()
    assert len(lines)==2657
    groups={}
    for line in lines:
        assert len(line)==79 and line[0]==94 and all(63<=x<=126 for x in line)
        g=[0]*31
        k=0
        for i in range(31):
            for j in range(i):
                if ((line[1+k//6]-63)>>(5-k%6))&1:
                    g[i]|=1<<j
                    g[j]|=1<<i
                k+=1
        assert sum(v.bit_count() for v in g)==146
        assert all(not (v&g[j]) for v in g for j in bits(v))
        assert not indep(g,2**31-1,10)
        groups.setdefault(signature(g),[]).append(g)
    for group in groups.values():
        if len(group)>1:
            rooted=[tuple(sorted(signature(g,i) for i in range(31))) for g in group]
            assert len(set(rooted))==len(group)
    print(len(lines),"distinct valid graphs on 31 vertices",flush=True)

def initial():
    T=improved()
    assert [T[9][n] for n in range(26,39)]==[40,45,51,58,66,73,81,90,99,107,117,128,139]
    for n,m,a,c,budget in [(37,100,4,78,14),(38,109,3,91,30),(39,118,5,87,29)]:
        assert T[10][n]+int(n==39)==m and (n-2*a)*m-n*c==budget
        C=[d*d+T[9][n-1-d]-a*d-c for d in range(11)]
        D=[m-T[9][n-1-d] for d in range(11)]
        assert min(C)>=0
        if n==37:
            assert all(C[d]>=3*(5-d) for d in range(11))
            assert all(4*d+1>D[d] for d in range(4))
            assert all(C[d]+(d==5)>=6-d for d in range(11))
            assert 6*n-2*m-budget==8
        elif n==38:
            assert D[:4]==[-19,-8,2,10] and C[3]*4>budget
            assert all(C[d]+(d in (5,6))>=1 for d in range(11))
            assert n-budget==8
        else:
            assert D[:4]==[-21,-10,1,11]
            assert 2*C[3]+C[4]>budget and 3*C[3]>budget
            assert all(C[d]+(d==6)>=7-d for d in range(11))
            assert 7*n-2*m-budget==8

def replay():
    with tempfile.TemporaryDirectory() as dst:
        exe=pathlib.Path(dst)/'overlap'
        subprocess.run(['g++','-std=c++17','-O3','-march=native',
                        str(HERE/'Order67LowerOverlap.cpp'),'-o',str(exe)],check=True)
        for n,d in [(37,5),(38,5),(38,6),(39,6)]:
            data=FILE31.read_bytes() if n-d-1==31 else gzip.decompress(FILE32.read_bytes())
            subprocess.run([str(exe),str(n),str(d)],input=data,check=True)

if __name__=='__main__':
    initial()
    verify31()
    verify(FILE32)
    replay()
    rows=propagate({(10,37):101,(10,38):110,(10,39):119,(11,47):168,(12,51):178,(12,58):261})
    assert [rows[12][n] for n in range(51,59)]==[178,190,201,213,225,237,250,261]
    assert [rows[13][n] for n in range(57,68)]==[208,219,231,243,256,270,282,296,310,324,338]
    print("n T13(n) minimum_drop f_n[0..13]")
    compare(rows)
