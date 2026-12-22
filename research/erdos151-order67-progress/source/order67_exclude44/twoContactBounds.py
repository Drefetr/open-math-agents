"""Two tens with two common contacts. Bound their private links and contact degrees."""
from proof import *
from link9 import L, links

ten = [a for a in links(10) if max(map(len, a)) <= 5]
assert len(ten) == 866
private = []
for a in ten:
    t = sum(map(len, a)) // 2
    for i,h in enumerate(a):
        for j in h:
            private.append(t - len(h) - len(a[j]) + 1)
assert max(private) == 14
print('Largest private edge count', max(private))
# In a contact link, v and x are nonadjacent with one common neighbour.
# The remaining n - 1 - deg(v) - deg(x) positions are in Y.
for n in (8, 9, 10):
    sizes = []
    for a in L + ten:
        if len(a) != n or max(map(len, a)) > 5:
            continue
        for v,h in enumerate(a):
            for x,k in enumerate(a):
                if x != v and x not in h and len(h & k) == 1:
                    sizes.append(n - 1 - len(h) - len(k))
    assert min(sizes) >= 1
    print('Contact degree', n, 'pairs', len(sizes), 'least neighbours in Y', min(sizes))
