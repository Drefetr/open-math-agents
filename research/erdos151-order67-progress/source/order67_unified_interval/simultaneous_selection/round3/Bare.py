"""Apply the Hall inequalities to the common original, both signed
hosts and both completions. All internal bare counts are edge counts.
"""
from functools import cache

FIRST = {26:(645,990,453,22350), 27:(269,418,185,10623),
         28:(4845,7290,3309,219390), 29:(213,306,144,10917)}
SECOND = {26:(603,411,20334),28:(429,285,18678),29:(222,150,10938)}


def hall(a,e,u,z):
    assert u>=0 and z>=0
    if a not in FIRST:
        return True
    t,b,s,m=FIRST[a]
    if t*e+b*z+s*u>m:
        return False
    if z==0 and a in SECOND:
        t,s,m=SECOND[a]
        return t*e+s*u<=m
    return True


@cache
def side(a,e,c,d,D,K,z):
    if not hall(a,e,d-e-c,z):
        return False
    u=D-e-c
    return any(K[0]<=5*a-e-u-2*b<=K[1] and hall(a,e,u,b)
               for b in range(z,z+(d-D)//2+1))


def possible(a,e0,d0,c0,e,c,d,t,D,B,K,L,p,zlo,zhi):
    i=(e0-e)//2
    return sum(1<<z for z in range(zlo,zhi+1)
               if hall(a,e0,d0-e0-c0,z)
               and side(a,e,c,d,D,K,z+p) and side(a,e,c,t,B,L,z+i-p))
