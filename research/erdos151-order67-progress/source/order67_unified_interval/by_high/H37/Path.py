"""Successive inherited deletions and the score test at H=37."""
from functools import cache
from itertools import combinations
from Contact import profiles
from deletion import terminal
from deletion_rows import F12


# Edge floors for INDIVIDUAL witnesses. The restrictions are inherited.
MIN = {27: 125, 28: 125, 29: 127, 30: 130}


@cache
def incident(s, t, p):
    """s vertices omitted, the first t chosen live in order, first p independent.
    For a closed pure neighbourhood, t=0, even if some anchors are active.
    """
    assert 0 <= t <= s <= 3 and 0 <= p <= s
    pairs = list(combinations(range(s), 2))
    best = 8*s
    for bits in range(1 << len(pairs)):
        edges = [e for i,e in enumerate(pairs) if bits >> i & 1]
        if any(y < p for x,y in edges):
            continue
        excess = sum(y < t for x,y in edges)
        best = min(best, 8*s + excess - len(edges))
    return best


def possible(a, U, t, p):
    return [q for q in range(27, a-max(t,p)+1)
            if U >= MIN[q] + incident(a-q,t,p)]


def hit(a, E):
    U = 4*a+E//2
    return next(i for i in range(1, a-25) if not possible(a, U, 0, i))


def greedy(key):
    H,a,E,D,e,j=key
    assert H==37
    return bool(possible(a,4*a+E//2,j-1,0))


@cache
def scores(a,D,u,j):
    W,Q=terminal(j,True)
    for i in range(j):
        # Retain the actual initial active width. Later use only surviving
        # critical degree and at most 5i inherited bare incidences lost.
        if i==0:
            w=18-(D+u)//a
        else:
            w=min(18-(2*D+10*i-2*(MIN[q]-4*q))//q
                  for q in range(27+j-1-i,a-i+1))
        w=max(9,w)
        W+=2*w
        Q+=51*w+56
    return W,Q


@cache
def profile_bonus(r,m,c,S,T):
    return max((76*f+52*g+26*h for s,t,f,g,h,*_ in profiles(r,m,c)
                if s==S and t==T),default=-100000)


def score_filter(key,c,m,S,T,mask):
    H,a,E,D,e,j=key
    r=30-a
    u=D-e-c
    W,Q=scores(a,D,u,j)
    loss=D+u+abs(S-8*r)
    bonus=profile_bonus(r,m,c,S,T)
    assert bonus>=0
    w0=1206-loss+8*m-T
    q0=522*67-29*loss+bonus
    # 8P+4B <= min(8X,4X+4P,12P) with P at most 37-m.
    cap=37-m
    lo=max(-((w0-W)//2),-((q0-Q)//52),-((q0+4*cap-Q)//48),
           -((q0+12*cap-Q)//44))
    return mask & (-1 << max(0,lo))


@cache
def due(g,d,p):
    """Twice the cost of finishing after deleting a pure closed star."""
    return min(4*F12[66-d-i-41]+18*i for i in range(max(0,g-p)+1))
