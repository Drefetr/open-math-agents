"""The common edge at two tied tens in the 37-edge boundary."""
from proof import *
from link9 import L, links
from collections import Counter
from csv import reader

# In the link of a light common neighbour, v and x are nonadjacent.
# Their only common neighbour in this link is the other light vertex.
pairs = Counter()
for a in L[:7]:
    for i in range(8):
        for j in range(8):
            if i == j or j in a[i] or len(a[i] & a[j]) != 1:
                continue
            pairs[len(a[i]), len(a[j])] += 1
possible = {p for p in pairs if min(p) >= 3}
assert possible == {(3, 3)}
print('Ordered pairs with both degrees at least three', pairs[3,3])

count = 0
for a in links(10):
    d = list(map(len,a))
    if sum(d) != 40 or max(d) > 5:
        continue
    count += 1
    assert min(d) >= 3
    assert all(d[i] != 3 or d[j] != 3 for i in range(10) for j in a[i])
    print('Twenty-edge link', sorted(d))
assert count == 2
rows = [r for r in reader(open('domain38.csv')) if r[0]=='heavy10' and r[-1]=='37']
assert len(rows) == 184
print('Profiles at 37',len(rows))
