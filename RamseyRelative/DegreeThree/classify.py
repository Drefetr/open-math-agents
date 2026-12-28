"""Independent finite check of the all-marked link split in Repair.md."""
from itertools import combinations
from collections import Counter
from links import signed, subsets, bits, independent


def has_two_shores(g,k):
    support = sum(1<<j for j,row in enumerate(k) if row)
    return any(independent(g,s) and independent(g,support^s)
               for s in subsets(support))


def exchange(h,k):
    # Keep h, discard k. Test all two-vertex covers of k differing by one point.
    covers = [s for s in subsets(63) if s.bit_count()==2 and independent(k,63^s)]
    for a,b in combinations(covers,2):
        if a&b:
            x,y = bits(a^b)
            if (h[x]^h[y]) & ~(a|b):
                return True
    return False


def exceptional(g,h,k):
    if not all(row.bit_count()==1 for row in h):
        return False
    hubs = [v for v,row in enumerate(k) if row.bit_count()==2]
    if len(hubs)!=2:
        return False
    x,y = hubs
    leaves = 63^(1<<x)^(1<<y)
    if k[x]|k[y]!=leaves or h[x]&k[y]==0 or h[y]&k[x]==0:
        return False
    a,b = list(bits(leaves^(h[x]|h[y])))
    return bool(h[a]>>b&1 and g[a]&g[b]==0)


def check():
    totals = Counter()
    for g,h,k in signed(6,3):
        if has_two_shores(g,h) or has_two_shores(g,k):
            totals['direct'] += 1
        elif exchange(h,k) or exchange(k,h):
            totals['exchange'] += 1
        else:
            assert exceptional(g,h,k) or exceptional(g,k,h)
            assert all(g) and not any(independent(g,s) and independent(g,63^s)
                                      for s in subsets(63))
            totals['remaining'] += 1
    print('All-marked link patterns: two shores, exchange, exceptional:',
          totals['direct'],totals['exchange'],totals['remaining'])
    assert totals == dict(direct=74667,exchange=504,remaining=72)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    check()
