"""Fixed independence upper bounds and simultaneous class incidences."""
from functools import cache
from itertools import combinations_with_replacement
from Six import RAMSEY as SMALL, bonus, remove

RAMSEY = SMALL + (23, 28)


def worst(q, k, t, limit):
    yield remove(q, k-1)
    for top in combinations_with_replacement(range(4), k):
        if sum(top) >= t:
            continue
        tail = tuple(c-top.count(i) for i,c in enumerate(q))
        if min(tail) >= 0:
            yield remove(tail, limit-k, top[0])


@cache
def force(p, k, t, limit):
    if sum(p) < k or t > 3*k:
        return False
    r = RAMSEY[k]
    if sum(p) >= r and bonus(remove(p,r-k))-bonus(remove(p,r)) >= t:
        return True
    if k == 1:
        return False
    for i in range(4):
        if p[i]:
            q = list(p)
            q[i] -= 1
            if all(force(v,k-1,t-i,limit) for v in worst(tuple(q),k,t,limit)):
                return True
    return False


def rows(p, i, k, t):
    """Neighbour populations at a vertex in class i."""
    q = list(p)
    q[i] -= 1
    for f in range(min(k,q[3])+1):
        for c in range(min(k-f,q[2])+1):
            for b in range(min(k-f-c,q[1])+1):
                lo = max(0, sum(p)-RAMSEY[k]-f-c-b)
                for a in range(lo, min(k-f-c-b,q[0])+1):
                    h = (a,b,c,f)
                    if sum(h) == k and bonus(h) >= t:
                        continue
                    g = tuple(x-y for x,y in zip(q,h))
                    if possible(g,k-1,t-i):
                        yield h


@cache
def possible(p, k, t):
    """Necessary if alpha <= k and no independent k has bonus >= t."""
    if sum(p) >= RAMSEY[k+1]:
        return False
    if sum(p) < k or t > 3*k:
        return True
    if force(p,k,t,k):
        return False
    if k == 1:
        return max(i for i in range(4) if p[i]) < t
    keys = [i for i in range(4) if p[i]]
    choices = {i:list(rows(p,i,k,t)) for i in keys}
    if not all(choices.values()):
        return False

    def cross(A, B, opt):
        return sum(p[i]*opt(sum(h[j] for j in B) for h in choices[i]) for i in A)

    for mask in range(1,8):
        A = [i for i in keys if mask >> i & 1]
        B = [i for i in keys if i not in A]
        if (cross(A,B,min) > cross(B,A,max) or
                cross(B,A,min) > cross(A,B,max)):
            return False
    return True


def profiles(k, W, floor):
    for n in range(RAMSEY[k],RAMSEY[k+1]):
        for a in range(n+1):
            for b in range(n+1-a):
                for c in range(n+1-a-b):
                    p = (a,b,c,n-a-b-c)
                    if n+bonus(p) < floor:
                        continue
                    if k == 7 and force(p,6,W-60,7):
                        continue
                    if possible(p,k,W-10*k):
                        yield p


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for k in (6,7):
        for W, floor in enumerate((72,73,76,78,80,83,84), start=72):
            assert 91-(4*22-floor) >= W
            left = list(profiles(k,W,floor))
            print("k", k, "weight", W, "X >=", floor, "exceptions", len(left), flush=True)
            assert not left, left[:1]
