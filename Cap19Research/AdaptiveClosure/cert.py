"""Integer arithmetic for parametric adaptive prices."""
from functools import cache
from math import comb
from fractions import Fraction as Q
from comparison import pure_floor as floor

if not __debug__:
    raise RuntimeError("Run without -O")


@cache
def branch(C,q,beta,b,s,k):
    A = 4*C - 16
    if not k:
        if b == beta:
            return q*A + 2*q*b
        return q*A + (2*q+2)*b - 4*q*(C-8) + 2*q*b//s
    l = k+q
    extra = 2*(q-1)*((s+l)*(b+8*k) + 8*l*s)//s
    return A*l + (l*branch(C,q,beta,b,s-1,k-1) + extra)//(l-1)

def payment(C,q,beta,s,k):
    gap = s-q-k
    assert gap >= 0 and k >= 0
    raw = min(branch(C,q,beta,b,s,k) for b in (beta,beta+8))
    return (raw - 2*(q-1)*(C-8)*min(k,gap//11)
            - 4*(k+q)*max(0,C-beta)*min(k,gap//(q-1)))

@cache
def private(i):
    if i == 0: return 0
    p = private(i-1)+i+1
    return p - p*i%2

@cache
def column(C,j):
    return max(min(C-2+z,2*z+private(j-z)) for z in range(j+1))

@cache
def bill(C,d,b):
    return max(2*(C+2+(j>1))*(C+1-d-j) + 2*j*b + (d-b)*column(C,j)
               for j in range(1,C+2-d))

def Z(C,m,d):
    return 2*(d*d+floor(C-1,max(0,m-1-d)))-m*d

def types(C):
    for z in range(C+1):
        if z == 1: continue
        for b in range(C-z+1):
            for a in range(b+1):
                for w in range(z+1):
                    yield (0,z,b,a,w)
                    if w >= 8: yield (1,z,b,a,w)

def terms(C,n,s,row):
    L,z,b,a,w = row
    d,h,o,x = z+b,b-a,z-w,s-a-w
    D = bill(C,d,b)
    J = 2*(h+o)*a+o*w
    F = (2*(a+w)*b+w*z-(z==0)*max(0,16*a-D)
         - (2*b+z+24+4*(n-1-d)-D if L else w))
    G = J - 2*(a==0)*h - (0 if L else w+max(4*x-D,-2*b))
    H = J - (0 if L else w+max(4*x-D,2*max(0,x-comb(C-d+3,3)+1)))
    return (d+b,L*(2*(C-8-b)+a),L*(w-8),F,G,H,L*b-a,L*z-w,
            L*(2*(C-d)+o))

def reverse(row):
    L,z,b,a,w = row
    return (1-L,z,b,b-a,z-w)

def offset(C,n,s,row,p):
    rev,*p = p
    if rev: s,row = n-s,reverse(row)
    L,z,b,a,w = row
    h,o = b-a,z-w
    supply = h*max(0,2*a-2*(a==0)-p[1-L])+o*max(0,2*a+w-p[3-L])
    need = 4*(s-a-w)+w-bill(C,z+b,b)-a*p[0]-h*p[1]-w*p[2]-o*p[3]
    return supply - (0 if L else max(0,need))
