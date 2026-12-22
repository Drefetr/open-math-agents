# Forced paths at order 29

Consider an individual K₄-free edge-minimal noncolourable Q on 29
nonisolated vertices, inherited marked edges, 128 or 129 edges M,
and degrees eight through twelve. Here `lights` are the eights of Q.
The proof is computer-assisted outside Lean.

At a root v with degree d=8,9 take any listed three-vertex path P=abc
from [Seeds](../../../critical_transfer/round3/Seeds.py). In Q−v no good
colouring makes both path edges red by
[the seed argument](../../../critical_transfer/round3/Cascade.md).
Take an induced failure of minimum order preserving P and then
an edge-minimal failure therein. Write T for the omitted vertices
including v, r=|T|, W for the remaining vertices off P. All vertices
in W have degree at least eight in the failure by restoration.
The [order-19 extension](../../../critical_transfer/round3/Path19.md)
gives r≤9. Its pivot argument is independent of the order of Q.
In particular all three path positions have lost v, giving at most
3·11−4=29 incidences into 16 outside positions, short of 32 if
none has degree at least nine. Equivalently use
[the order-19 transfer](../../../simultaneous_selection/round5/PathRank.md).

Let K be the ordered triple of degrees on P in the **induced** Q−T and
i the corresponding path degrees 1,2,1. The
[folded rank inequality](../../H36/Small.md) gives

    760(26−r)+312 ≤ 1524(2M−232−Δ) + Σ [1524(8−K) + gain(K,i)],
    Δ = 8r + 2 Σ_T (deg_Q−8) − 2 e_Q(T).

Indeed, use the free-edge rank proof with the two path columns
added together, treating P as heavy in the mixed charges within
the failure. The degree loss is counted in Q before any extra edge
deletions. At path positions the true degrees in the failure are at
least 6−i and at most K≤11. The gain bounds are nondecreasing over
this range. The local estimates used here have no hypothesis on
the global excess. For M=129 lower the bound at middle degree eight
from 2384 to 2208 by [Path26](../../../critical_transfer/round5/Path26.md).
Its crossing estimate B has f=6, h≤12 and t*≤16 here. This modified
table is still nondecreasing, with increments below 1524, so each
summand in brackets decreases with K.

## 128 edges

At r=3 split according to Δ. At 18 the omissions are an all-light
triangle. Every light path position sees at most one omission by
the all-light diamond exclusion, and a heavier one at most two by
K₄-freeness. Thus K≥7 individually. At 20 the omissions are a triangle
or an all-light path. A light position cannot see all three, giving
K≥6 individually. At Δ≥22 use K≥5. For r=4 through 9 take the
[drop bounds](../../../active_contacts/Deletion.md) 24,26,28,28,28,28
and K≥max(6−i,8−r). [Path128.py](Path128.py) computes the respective
shortfalls 126,546,244,1230,3518,5806,5046,4286,3526. Hence r≤2.

All light neighbours of v outside P must be omitted. Thus there is
at most one. If there is one u, then each common neighbour of u
and v outside P has lost two neighbours and has degree at least ten
in Q.

## 129 edges

For r=4 use the [omitted-set bounds](../../../critical_transfer/round4/Path20.md).
At Δ=24 the sum of 8−K is at most eight. Otherwise Δ≥26. At r=5
through 9 use the preceding drop bounds. The gaps are respectively
150,1230,470,2758,1998,1238,478. Thus r≤3.

For every path omit all lights in the link outside it. More than two
is impossible. If two are omitted, every other position of the link
outside P must survive. Thus any of these seeing either omitted light
has Q-degree at least ten, and if it sees both at least eleven.
Mark the implied positions of degree at least ten across **all** paths,
along with the mandatory positions in the seed. These are degree
restrictions on the single graph Q, even when the failures differ.

For a path with two off-path lights u,w test the omissions T={v,u,w}.
For a path with just one such light u, try each off-path neighbour w
of u in the link that could be a nine, assuming it is a nine.
Then w has lost v,u, so again T={v,u,w}. Compute Δ from the three
degrees and incidences. At each path position lower-bound K by its
Q-degree floor (eight, nine, or ten using the marks), less one for
v and one per adjacency to u,w. Use these lower bounds in the
decreasing bracket terms. [Path129.py](Path129.py), with the seeds
file as sole argument, rejects all 5,840 tests at Δ=22 and 1,835
at Δ=20. It skips 118 tests at Δ=18. The seed pass before these
tests already discards 3,943 seeds.

Thus any two off-path lights must be adjacent at a light root.
A single off-path light forces every one of its neighbours in the
link outside the path to have degree at least ten. This latter
conclusion needs no claim about a possibly omitted vertex outside
the link.
