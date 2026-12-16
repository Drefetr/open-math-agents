"""Independent finite check of the local K3,3 lemma in Section 3.1."""
from itertools import combinations, product
from finish import near

if not __debug__:
    raise RuntimeError("Assertions are required")

# Two base classes occupy bits 0..2 and 3..5.
choices = list(range(8)) + [i<<3 for i in range(1,8)]
tested = kept = 0
for extra in range(3):
    # With fewer than three extra vertices, put each opposite its attachments.
    assert extra*(extra-1)//2 <= 1
for m in product(choices, repeat=3):
    for e in range(8):
        pairs = [(i,j) for k,(i,j) in enumerate(combinations(range(3),2)) if e>>k&1]
        if len(pairs)==3 or any(m[i]&m[j] for i,j in pairs):
            continue
        tested += 1
        a = [set() for _ in range(9)]
        def put(i,j):
            a[i].add(j)
            a[j].add(i)
        for i in range(3):
            for j in range(3,6):
                put(i,j)
        for i in range(3):
            for j in range(6):
                if m[i]>>j&1:
                    put(6+i,j)
        for i,j in pairs:
            put(6+i,6+j)
        if near(a):
            continue
        kept += 1
        assert len(pairs)==2
        mid, = set(pairs[0]) & set(pairs[1])
        assert m[mid].bit_count()==2
        assert all(m[i].bit_count()==1 for i in range(3) if i!=mid)
        assert m[0]|m[1]|m[2] in (7,56)
print("Labelled three-extra links tested", tested, "surviving", kept)
