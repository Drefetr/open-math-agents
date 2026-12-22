"""Admissible internal signatures at a tied ten with at most one unit outside."""
from proof import *
from link9 import links, combinations
seen = set()
count = 0
for a in links(10):
    if max(map(len,a))>5 or sum(map(len,a))!=40:
        continue
    count += 1
    assert min(map(len,a)) >= 3
    for d in range(3,8):
        for h in combinations(range(10),d):
            H=set(h)
            C=set(range(10))-H
            if not any(a[i]&C for i in C):
                continue
            if sum(len(a[i])==5 for i in C)>1:
                continue
            z=tuple(sorted(sum(1<<(4*len(a[j]&H)) for j in a[i]&H) for i in H))
            seen.add(z)
assert count==2
for z in sorted(seen):
    print(len(z),*z)
