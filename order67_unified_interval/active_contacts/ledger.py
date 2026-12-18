"""The unaggregated active-root identity and its bridge to the price rows."""
from collections import Counter

from contacts import profiles, vertex, strong


def terms(tag):
    """Linear contributions before aggregating identical matrix columns.
    Supply physical multiplicities on v, rho, J, X, Y, Z, iso, otherClip,
    clip10,...,clip13 and floorSlack. The state, peel and aggregate clip tags
    are omitted here. X is the AAO triangle tag. Pure excess is named pureX.
    """
    kind = tag[0]
    if kind == 'v':
        _, d, b, k, p, q, t = tag
        h, w = d-b, d+b
        A = int(k > 0)
        I = int(not A and b <= 5)
        eps = k-8*A
        f = A*(6-11*eps-16*b-(w-4)*k-18*(h-k)+strong(d,b))
        z = Counter(a=A,E=eps,e=A*(q-8),D=A*(5-b),twice_i=A*(q-k),
                    c=(1-A)*q,u=A*(13-d),Bplus=2*p*max(0,b-9),
                    Bminus=2*p*max(0,9-b),F=f,M=(21-w)*(q-k),
                    AI_bare=I*p,AI_marked=I*q,internal_bare_ends=A*p,
                    pureX=max(0,b-9),raw=2*p*(b-1)+(w-1)*q-3*k-A*strong(d,b))
        if not h:
            z['pure'+str(b)] = 1
        return z
    if kind in ('rho','J','X','Y','Z'):
        return Counter({kind:1,'raw':-{'rho':6,'J':6,'X':4,'Y':2,'Z':0}[kind]})
    if kind in ('otherClip','clip10','clip11','clip12','clip13'):
        return Counter({kind:1,'K_A':1,'raw':-1})
    assert kind in ('iso','floorSlack')
    return Counter({kind:1,'raw':-1})


def balance(z):
    return (6*z['a']+z['Bplus']-11*z['E']-z['Bminus']-z['F']-z['M']
            -6*z['rho']-6*z['J']-4*z['X']-2*z['Y']+2*z['twice_i']+2*z['c']
            -z['K_A']-z['iso']-z['floorSlack'])


def audit(population):
    total = Counter()
    for tag, count in population.items():
        assert type(count) is int and count >= 0
        total.update({k:v*count for k,v in terms(tag).items()})
    assert total['twice_i'] % 2 == 0
    total['i'] = total['twice_i']//2
    assert total['e'] == total['E']+2*total['i']
    assert total['D'] == total['e']+total['c']+total['u']
    assert balance(total) == total['raw'] == 0
    return total


def check():
    count = 0
    for a in range(24,35):
        for v in profiles(a):
            z = terms(('v',*v))
            r, obj = vertex(a,*v)
            assert z['raw'] == r['activeRaw']
            assert z['raw'] == balance(z)+16*r['spokes']+18*r['marked']
            assert z['Bplus'] == obj['gross'] and z['pureX'] == obj['X']
            assert z['e'] == z['E']+z['twice_i']
            assert z['AI_bare'] == obj['AI']
            assert z['D'] == z['e']+z['c']+z['u']-r['marked']
            count += 1
    for name in 'rho J X Y Z iso otherClip floorSlack clip10 clip11 clip12 clip13'.split():
        z = terms((name,))
        assert z['raw'] == balance(z)
    print('Checked', count, 'vertex columns and 12 separate loss or triangle columns')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
