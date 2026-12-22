"""Simultaneous comparison and exchange test on the all-pure exterior."""
from functools import cache

if not __debug__:
    raise RuntimeError('Assertions required')

# T[d] = T12(66-d) from active_contacts/deletion_rows.py.
T = dict(enumerate((289, 275, 261, 250, 237, 225, 213, 201, 190), 6))


def remainder(d, k):
    g = 2*d*(d-k) + 2*T[d] - 42*(d-9)
    return g - 608 + 26*(d-11) + 22*k


@cache
def zero_cost(D, u, S):
    # Each zero gets a separate comparison. Round up the maximum loss
    # of weighted degree on deleting one active outside its neighbourhood.
    return max(2*(T[d]-T[d+1]) - (450-D-u-6*d-2*S+24)//25 - remainder(d,0)
               for d in range(6,14))


@cache
def allowance(e, D, aa, u):
    """Maximum 4S+z*zero_cost at the stated cut, or None."""
    assert D==e+u
    p = 125-D-2*aa
    a, b = (70,145) if aa==0 else (58,169)
    budget = 20185-665*e-1130*aa-455*u
    best = None
    for z in range(43):
        for R in range(max(0,p-84+2*z), min(p,(budget-55*z)//a)+1):
            # For given z,R use the largest allowed S. The objective
            # is nondecreasing in S, including the zero correction.
            S = min(R,(budget-55*z-a*R)//b)
            if S<max(0,R-42+z):
                continue
            value = 4*S+z*zero_cost(D,u,S)
            if best is None or best<value:
                best = value
    return best


def passes(E, e, D, aa, u, X):
    """Apply only when the reduced-host marked cut vanishes."""
    assert D>=e+u and 16<=E<=e<=28
    if D!=e+u:
        return True
    cap = allowance(e,D,aa,u)
    p = 125-D-2*aa
    parity = 1-(u+X)%2
    return cap is not None and 26*(X-84)+cap >= 210+17*D+16*u-4*p+26*parity


def verify():
    for d in range(6,14):
        for k in range(1,d+1):
            assert remainder(d,k)+4*max(0,k-3)>=0
    for k in range(4,14):
        for a,b in ((70,145),(58,169)):
            assert a*(k-2)+b*(k-3)<=245*k-695
    for debt in range(6):
        for slack in range(debt+1):
            for cut in range(6-debt):
                assert (debt+slack)*cut<=4*debt+5*slack
    keys = ((26,26,0),(26,26,1),(26,27,0),(26,27,1),
            (26,28,0),(26,29,0),(28,28,0))
    gaps = []
    print('e,D,aa,u,allowance,gap_at_X88,first_X')
    for e,D,aa in keys:
        u = D-e
        p = 125-D-2*aa
        cap = allowance(e,D,aa,u)
        alt = max(4*S+z*zero_cost(D,u,S) for z in range(43)
                  for R in range(max(0,p-84+2*z),p+1)
                  for S in range(max(0,R-42+z),R+1)
                  if 55*z+(58*R+169*S if aa else 70*R+145*S)
                     <= 20185-665*e-1130*aa-455*u)
        assert cap==alt
        gap = 210+17*D+16*u-4*p+26*(1-u%2)-104-cap
        gaps.append(gap)
        first = next(x for x in range(88,169) if passes(26,e,D,aa,u,x))
        print(e,D,aa,u,cap,gap,first,sep=',')
        assert first>88
    assert gaps == [79,131,112,164,197,230,187]


if __name__=='__main__':
    verify()
