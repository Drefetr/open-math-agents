"""Check the common-column example in Common.md, before parent elimination."""
from Common import active, side, J
from Pair5 import load, data, joint, points, supports, completed, credit

if not __debug__:
    raise RuntimeError("Enable assertions")

load()
v,params=next(data())
assert (v.transport,v.id,v.a,v.E,v.D0,v.e0,v.c0,v.H,v.reverseH)==(1,106,26,16,16,16,0,41,41)
L,R,S,Z,T=params
assert min(J.bits(L))==min(J.bits(R))==79 and not S>>158&1 and S>>159&1
assert Z&T&1 and (0,0,0,0,1,1,159) in supports[v.supportID]
assert points[41,26,16,16,16,0,0][0,0]>>105&1
assert completed(26,16,0,16,0,0,0,0)>>105&1
assert credit(26,0,0,41,1,1,16,16,16)<=105
rows=((1,11,12,3),(7,11,12,4),(19,12,12,3),(6,13,13,3),(8,5,7,1))
assert sum(k for k,b,x,p in rows if b>=6)==33
assert sum(k for k,b,x,p in rows if b<=5)==8
assert sum(k*p for k,b,x,p in rows)==114==16*4+10*5
assert sum(k*max(0,x-9) for k,b,x,p in rows)==105
score=active(26,16,0,0,0,0,0,0,0,0)
assert score==-199030600
for k,b,x,p in rows:
    assert (b,x,x) in J.atoms(0,int(b<=5),0,0) and p<=b
    score+=2*k*side(26,16,0,0,0,x)[p]
assert score==14267400
rel,_,_,_=joint(v,*params)
assert dict(rel)[105]>>105&1
print('Transport 1 passes the common score at (105,105), before structural cuts.')
