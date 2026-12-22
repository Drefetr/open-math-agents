# Exterior bounds at order 26

Let C be a 26-set with internal marked minimum degree eight in an order-67
host as in [RoundTwo](../RoundTwo.md), with maximum total degree thirteen,
no safe fourteen and no K₄. Use all ambient edges, with their original
labels, in contact and safety tests. Let J be any spanning subgraph of the inherited
marked graph of C of minimum degree eight, for example an individual
witness Q, a critical union on C or all the internal marked edges. For Q the degree hypothesis follows by the
degree-seven restoration in RoundTwo. No maximality of the active support
or completeness of J is needed.

For v in C put S = N_J(v), d = |S|. Each edge inside S lies in an ambient
triangle with v and a triangle inside S would give a K₄. Thus S is safe.
Write σ(x) = 13 − deg_G(x). The table bounds **both** the J-degree
excess on S and the larger sum
Σ over x in S of (degree of x in G[C] − 8 + σ(x)).

| d | Safe-set floor | Floor with common marked neighbour in C | Upper bound on sum |
|---:|---:|---:|---:|
| 8 | 25 | 25 | 15 |
| 9 | 30 | 30 | 15 |
| 10 | 37 | 37 | 13 |
| 11 | 43 | 43 | 12 |
| 12 | 54 | 56 | 4 |
| 13 | 69 | 69 | −4 |

The ordinary floors apply to open neighbourhoods in G[C] as well, even
with bare spokes. In particular degree thirteen in G[C] is impossible.
For a root of J-degree twelve
at least eight neighbours have J-degree eight. Any r specified neighbours
together have at least 5r−4 exterior contacts, counted with multiplicity.
The floors count contacts into **41** vertices, clipping each exterior
multiplicity at two. They are lower bounds only.

## Comparison and ordinary floors

Write Y = V(G) ∖ C. The argument only needs a good colouring of the
inherited marked graph on Y. This holds throughout the historical interval
with H ≥ 33. All vertices of C are lows because each has at least eight
marked neighbours. At most eight lows remain in Y. Any minimal obstruction
there would use only these lows and have minimum degree eight, impossible.
Thus this step also follows without the order-25 theorem. In a fixed good
colouring use the graph F on Y consisting of all bare edges and one marked
colour. F is triangle-free and every independent set in F is safe in G.

For any safe d-set S in C use [Coverage](../../inactive_recurrence/Coverage.md)
and the audited [private group bounds](../../integration/round3/Private.md).
Let c be the number of reached vertices in Y, l the number reached exactly
once via a marked edge. For each anchor in S select a maximum independent
subset in G of its marked singles, j positions in total. If r₅ anchors
have five marked singles, then l ≤ 2j+r₅ by triangle-freeness on at
most five positions at each anchor. Let W consist of the unreached and
selected vertices. Set q = c−j and z = |W| = 41−q. Form one private
group per anchor of its bare singles, P vertices in total.

An independent set in F on W and any i groups extends safely by the other
d−i anchors. All remaining contacts from this set to those anchors are
selected marked singles, independent at each anchor. Thus the independence
bound is 13−d+i. Each group is independent in G by bareness. This gives
the hypotheses of the private bounds. If B bounds P+r₅, clipped coverage
is at least

    2c−l−P ≥ max(q, 2q−B).

Here coverage is also at least c. Use the following B entries in decreasing
order from the maximum z, then d min(5,14−d) elsewhere.

| d | Maximum z | Special entries |
|---:|---:|:---|
| 8 | 17 | 21 |
| 9 | 13 | 18, 26, 30 |
| 10 | 8 | 24, 30, 33, 35 |
| 11 | 5 | 22, 26 |
| 12 | 2 | |
| 13 | 0 | |

The weaker 40 at (8,16) suffices. Minimising over z gives the ordinary
floors above. The total number of contacts before clipping equals 5d
minus the larger sum in the theorem. This proves the stated transfer.

## Two disjoint neighbourhoods at twelve

Suppose d = 12, z = 2 and v in C has marked edges to all anchors. W spans an edge in F
by the independence bound one. Each group of size two meets both ends
of that edge by adjacency in F, since otherwise a group together with
one endpoint would violate the independence bound two. Triangle-freeness
then makes these edges a matching.

Let t count the groups of size two. In the subgraph of F on W and these
groups the two open neighbourhoods of the endpoints of W are disjoint
independent sets, each of size 1+t. At most one exterior position sees v,
so choose a neighbourhood avoiding all such contacts. Adjoin the other
12−t anchors as above to get a safe thirteen. If t ≥ 11, at most one
anchor was adjoined. Any such anchor is a marked neighbour of v and the chosen
exterior positions all miss v. Adding v therefore gives a safe fourteen,
impossible. This gives t ≤ 10 for a marked star. A group contributes at
most two to P+r₅, and at most one unless it is a double group. Therefore
B = 22 works and the floor rises to 56. At z ≤ 1 the ordinary floor is
already at least 56.

## Degree-sensitive costs

Let s = Σ over x in S of (deg_J(x)−8) and let nᵢ count the neighbours
of J-degree i. Use the ordinary bounds even if the common-neighbour
improvement is unavailable. An anchor of degree p contributes at most
min(14−d,13−p) to P+r₅, since five marked singles leave its bare
group empty. At (d,z) = (9,11), (10,6), (10,5) the audited bounds
also limit the sum of positive parts above three to 3, 3, 5 respectively.
Intersect the group caps with these bounds. In particular the following
are necessary.

* At d = 9, s = 15 requires n₁₁ = n₁₂ = 0.
* At d = 10, s = 13 requires n₁₁+n₁₂ = 0 or n₁₀+2n₁₁+3n₁₂ ≤ 3.
* At d = 11, s+n₁₁+2n₁₂ ≤ 12.

Run `python3 -B critical_transfer/round5/Exterior.py` from
`order67_unified_interval`. The checker compares the ordinary floors to
[the Hall routine](../../hall/Order67HallStreams.py) and tests the refined
conditions on every multiset of degrees 8–12 of the indicated cardinality.
These are local multisets, separate from populations and record counts.
The proof uses the historical private comparisons at revision
`96ac27ea986b23e75eeb0a1afb66978af37bc26c`. No new Lean check is claimed.
