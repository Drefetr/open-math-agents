"""Independent integer verification of H39-P uses. Prices.py is not imported.

verify(e,u,c,n,X,B,index) returns a strictly positive margin, scaled by 28.
The caller proves every active singleton hits every minimal witness, and
checks all admissible refinements. Indices in Vectors.json start at one.
"""
import json
from functools import cache
from itertools import combinations_with_replacement
from pathlib import Path

if not __debug__:
    raise RuntimeError('H39-P audit needs assertions')

# The consulted part of active_contacts/deletion_rows.py, keyed by order.
F = {52:190, 53:201, 54:213, 55:225, 56:237, 57:250, 58:261, 59:275, 60:289}
vectors = json.loads(Path(__file__).with_name('Vectors.json').read_text())


@cache
def certificate(index):
    assert 1 <= index <= len(vectors)
    S,V,J,points = vectors[index-1]
    assert all(type(x) is int for x in [S,V,J]) and J >= 0
    # Enumerate by exterior degree t, then restore lexicographic order (d,p).
    labels = sorted((d,d-t) for t in range(14) for d in range(max(6,t),14)
                    if d <= 9 or d-t <= 17-d)
    assert len(points) == len(labels) == 60
    rows = []
    for (d,p), v in zip(labels,points):
        assert all(type(x) is int for x in v)
        l,z,b,g = v
        assert min(l,z) >= 0
        rows.append((d,p,l,z,b,g))

    # Net payment on a pure exterior slot when its opposite endpoint has
    # width w and k contacts. 2k majorises the weighted contact total.
    @cache
    def spare(w,k):
        return min(l*(28*w-(2*k if p==0 else 0))-28*(b+z*k)
                   for d,p,l,z,b,g in rows if d>p)

    def oriented(x,y):
        d,p,l,z,b,_ = x
        h,k = y[:2]
        return l*(56*h-(2*k if not p else 0))-28*(b+z*k)

    exterior = [x for x in rows if x[0]>x[1]]
    for x,y in combinations_with_replacement(exterior,2):
        assert oriented(x,y)+oriented(y,x) >= 0

    # Price every decomposition of an active degree into marked, bare-to-pure
    # and other bare slots. Subtract the prescribed V slope before majorising.
    charges = []
    for marked in range(8,14):
        for bare in range(14-marked):
            w = marked+2*bare
            charge = max(g-l*w for _,p,l,_,_,g in rows if p)
            for pure in range(bare+1):
                cost = J*(bare-pure)+charge*pure
                charges.append((13-bare-marked,cost-V*(marked-8)))
    U = max(y for x,y in charges if x==0)
    L = max(-((U-y)//x) for x,y in charges if x)
    assert all(U+L*x>=y for x,y in charges)
    minimum = min(r[2] for r in rows)

    @cache
    def envelope(P,empty,argument):
        # Cost per pure high. The argument contains the scaled average loss
        # when there are no active neighbours, and otherwise only the width.
        def price(d,p,l,z,b,g):
            remaining = 67-(1+d)-empty
            reach = 28-p - p*(13-(d-p))
            value = l*2*F[remaining]+z*reach+p*g+(d-p)*b
            value += P*minimum*max(9-d,0)-S*max(d-9,0)
            return 28*value-l*argument
        return min(price(*r) for r in rows if (r[1]==0)==empty)

    @cache
    def mixed(n):
        # Minimise the signed contribution directly. A state counts crossings,
        # the excess over the peeling floor, and a flag
        # encoding whether equality is permitted by the tightness condition.
        tax = minimum*(39-n)
        choices = []
        for h in (5,6,7):
            for j in range(max(0,h-(n-1)),h+1):
                # i bare neighbours in A, t pure neighbours, b total bare degree.
                best = min(28*(tax*(13-b-h)+J*i)
                           + t*spare(2*b+h,j+i)
                           for b in range(6,14-h) for i in range(b+1)
                           for t in range(b-i+1))
                over = h+j-10
                choices.append((j,over,(3,1,0)[h-5],best+14*tax*over))
        states = {(0,0,0):0}
        for _ in range(n):
            nxt = {}
            for (c,slack,equal),cost in states.items():
                for j,a,b,x in choices:
                    key = (c+j,slack+a,min(3,equal+b))
                    if key not in nxt or cost+x<nxt[key]:
                        nxt[key] = cost+x
            states = nxt
        totals = {}
        for (c,slack,equal),cost in states.items():
            if n and (c<3*n+2 or (slack==0 and equal<3)):
                continue
            if slack<0 or slack%2:
                continue
            if c not in totals or cost<totals[c]:
                totals[c]=cost
        return totals

    @cache
    def margin(e,u,c,n,X):
        P = 39-n
        ordinary_sum = 13*(28+n)-u+9*P+X
        parity = ordinary_sum % 2
        # Weighted edge total is ordinary degree sum minus marked edge count.
        # Replace sum(h+j) by 10n here, charging the difference in mixed().
        marked_base = 112+e//2+5*n
        width = ordinary_sum-parity-marked_base
        active = 2*(28*13-u)-(224+e+c)
        per_root = min(envelope(P,False,28*width),envelope(P,True,28*width-active))
        debits = 28*U+V*(e+c)+L*u+P*minimum*parity
        return P*per_root+28*(S*X-debits)+mixed(n)[c]
    return margin,J


def verify(e,u,c,n,X,B,index):
    assert e%2 == 0 and min(e,u,c,n,X,B)>=0 and n<=39
    margin,J = certificate(index)
    result = margin(e,u,c,n,X)+28*J*(2*B)
    assert result>0, (e,u,c,n,X,B,index,result)
    return result
