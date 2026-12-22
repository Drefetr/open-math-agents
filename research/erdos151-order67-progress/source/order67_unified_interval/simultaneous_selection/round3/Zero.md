# A safe ten-set and stronger bounds for both signs

All variables below refer to one **completed** successor of an original
noncolourable 33-high host. Use [RoundTwo](../transition/RoundTwo.md),
[Transport](../../integration/Transport.md) and
[TwoEnds](../../integration/TwoEnds.md). In particular every deletion
of an active vertex leaves a good colouring and the common marked exterior
support has size at most two. The two orientations use their own H, D and X.

**The old equality is impossible on either side**, including the 85
paired rows at H=40 and the one at H=37. Among all 135,929 paired rows
restricted to the 119 open Original5 IDs, this test raises both X bounds
in 91,228 rows, the first alone in 8,984 and the second alone in 30,627.
The remaining 5,090 bounds are unchanged. This is an independent test
before any other round-three cuts. The largest allowed X from Latest,
maximised at the same (H,a,E,D,e), is always at least five above the
new minimum. No route is rejected on this comparison alone.

| Completed endpoint | Old X floor | New X floor | Upper score at old floor |
|---|---:|---:|---:|
| H=40, a=27, E=e=18, D=18 |80|81|−3172|
| Same, D=19 |80|82|−2620|
| Same, D=20 |80|83|−9236|
| Same, D=21 |80|84|−8684|
| H=37, a=28, E=e=16, D=25, c=9 |85|88|−10244|

For r=0,1,2 the new projected minima of X−E are 63,67,72. In
particular X−E ≥ 63+4r. On each paired row add its own two bounds
before minimising. This gives the following updated targets.

| Sum of inactive counts | Old minimum of X₊+X₋−2E | New minimum | Sufficient upper cap to exclude |
|---:|---:|---:|---:|
|0|124|126|125|
|1|130|132|131|
|2|132|134|133|
|3|136|141|140|
|4|138|144|143|

## Safe sets on A

We need one consequence of [Caps](../../pure_neighbourhoods/five/Caps.md)
and [Nineteen](../../pure_neighbourhoods/five/Nineteen.md). In a region
of order n≥20 with no safe nine-set, at least n−17 ambient bare edges
are internal. Otherwise remove at most one endpoint of each to obtain
18 vertices without a bare pair. The final cap-eight extension theorem
in Caps bounds the region's order by 19. All safety labels are inherited.

**Claim.** If a≥27 and e≥16 then A contains a safe ten-set.
Here e counts all internal marked edges with the baseline 8a subtracted
from their doubled count, so e is even. Each vertex of A has at least eight internal
marked neighbours. Suppose the safe cap were nine. Each neighbourhood
is safe, so internal degrees are at most nine. Call vertices with nine
internal marked neighbours nines and the others eights. There are e
nines. The B internal bare edges are a matching on a set U of 2B eights
and 2B≤a−e.

At a nine v keep any independent four of its triangle-free link and
remove v and the other five neighbours. The remaining a−6 vertices have
safe cap eight by adjoining v. They therefore retain at least a−23 bare
edges. Thus d=B−(a−23) is zero or one, since a≥27 and e≥16. At most d
members of U were among the five removed neighbours, since a vertex
cannot see both ends of a bare edge. Every independent four in this
link therefore includes all but at most d of its U positions.

At an eight v keep an independent triple of its eight marked neighbours,
removing v, the other five marked neighbours and its bare neighbour if
present. The same argument leaves a−6 or a−7 vertices, still at least
20. If there is a bare neighbour the removal of v already uses one bare
edge. Thus at most d members of U occur in the five removed marked
positions in either case. Any specified one or two positions can be
avoided by the kept triple, since six vertices in a triangle-free link
contain an independent triple. Consequently each eight sees at most d
members of U by marked edges.

Write k(v) for the number of U neighbours of a nine. We show k(v)≤4.
For d=0 this follows from the independent four. At d=1 we first get
k(v)≤5. Suppose k(v)=5. Each independent four must use four of these
positions. They induce a matching by the restriction on eights. If all
five are independent, every neighbour of v outside U must hit at least
three of the five to avoid forming an independent four with three of
them. Thus these four outside neighbours are mutually nonadjacent, a
contradiction. If the matching has an edge, there is exactly one
since an independent four exists.
Each outside neighbour misses at least one end of that edge by
triangle-freeness and hence must touch at least two of the other three
U positions. Again the four outside neighbours are independent. This
proves the bound in all cases.

We now have (8−d)2B≤4e. With the preceding numerical bounds the only
cases left are a=27, B=4, e=16 or 18 and d=0. The 64 marked incidences
from U all go to nines. If j nines have k=4 then 64≤3e+j, so j≥10.

Fix a nine v with k=4. Its four U neighbours form an independent set I
containing one end of each bare pair. The other five neighbours form a
set Y. Each y in Y touches at least two positions of I, since every
independent four in the link must contain I. Thus every y is a nine.
There is a matching of size two in Y, since otherwise the edges would
form a star or be absent by triangle-freeness, leaving an independent
four there. On each matched edge yz, the two contact sets in I are
disjoint and hence complementary pairs. If k(y)=4, the two further U
neighbours of y would be the bare partners of the two I contacts of z.
Then z would miss all four U neighbours of y, contradicting the same
link requirement at y. The same argument applies to z. Hence every
nine with k=4 has at least four neighbours with k≤3.

Conversely a nine y with k≤3 sees at most three nines of k=4. Each
such neighbour shares at least two of its U positions, so any two
share a position with one another and cannot be adjacent in the link
at y. Four such neighbours would give an independent four missing
all U positions, although k(y)≥2 in that case. This forces
4j≤3(e−j), impossible. The claim follows.

A pure exterior vertex with no active neighbour will be called a zero
here. The graph on them is triangle-free. With a≥27 nine zeros would
supply an independent four to append to the safe ten-set. Thus there
are **at most eight**. At a=26 use a safe nine-set in an inner
neighbourhood since e>0, giving at most 13 zeros. The elementary Ramsey
bounds used here are R(3,3)≤6, R(3,4)≤9 and R(3,5)≤14. The first two
are proved in [Omit](../transition/Omit.md), and at fourteen use
five neighbours or nine nonneighbours.

## Charging the pure vertices with an active neighbour

Use the two triangle-free comparisons after each singleton deletion,
with the function φ of [Deletion](../../active_contacts/Deletion.md)
at order 66. At a vertex write b,h for bare and marked degrees, p,q for
the respective contacts into A and w=2b+h. For f the active indicator,
the summed comparison coefficient is

    −(a−f−p−q)φ(w) − p φ(w−2) − q φ(w−1).

The sum over vertices pays twice the sum of both closed-neighbourhood
slacks over all roots and all singleton deletions. This is the argument
of [Weighted](../../active_contacts/Weighted.md). In particular the
slacks of all pure vertices can be charged simultaneously.

Write u=D−e−c for total active degree slack, L=e+c+2u for the sum of
18−w over A. At an active vertex define

    δ = 18−w−(q−8) = 2(13−b−h)+h−q.

For a pure root y with p>0 write N for its neighbourhood, n=a−p and
β for the deficit allowance in [Coefficients](../../active_contacts/Coefficients.md).
For each deletion of an active neighbour, the sum of comparison slacks
at y is the same nonnegative constant. For deletion of x in A outside N
the increment relative to this constant is

    2(T₁₂(66−b)−T₁₂(65−b)) − w(x) + w(x,N),

where w(x,N) is edge weight into N with bare weight two and marked
weight one. This is equation (1) of Weighted. The bare contacts here
total at least max(0,2n−β). Every internal marked spoke at an active
member of N contributes as well, because N is independent. Consequently

    Σ_{x∈A∖N} (18−w(x)+w(x,N))
      ≥ L+8p+2 max(0,2n−β) − Σ_{v∈A∩N} δ(v).

Subtract the resulting doubled charge without the last term at each
such pure vertex. Refund at most 8(2u+c) over the active vertices,
because δ sums to 2u+c and δ>0 implies b≤4, hence at most four pure
neighbours. No charge is used at a zero. This is the extra correction
when replacing the critical-excess term of Weighted by L.

## Exact check

For each price t=96,116 add t(p−fb) at each vertex, summing to zero
by counting bare incidences. Since φ(18)=84 and each downward unit
through 18 increases φ by at least 58, the active subtotal including
the refund is bounded above by

    −(a−1)(84a+58L) − 58(8a+e) − t(5a−D) + 8(2u+c).

The checker also tests this bound one vertex at a time. For each pure
degree 6 through 13 use the permitted range of p in Coefficients, then
maximise the priced, charged coefficient at fixed excess contribution
and parity of 13−b. Only the first eight slots (thirteen at a=26)
allow p=0. Every admissible population can be permuted this way.
The dynamic program adds one slot at a time and keeps the maximum
sum for each total excess and parity. It has 67−a−support slots.

The support of size one has marked degree c. For size two use the
[Transport](../../integration/Transport.md) pattern of adjacent
degrees five and six, so q=h−1 on these two vertices. Enumerate their
bare degrees with 6≤b+h≤13 and exactly r below six in bare degree.
At each vertex maximise the uncharged priced coefficient over
0≤p≤b. Combine the two populations only at odd total degree deficiency,
including u from A. Both prices must allow a nonnegative total at the
same X. Their maximisers may differ.

Run `python3 -B Zero.py` in this directory. The function
`floor(H,a,E,D,e,c,support,minimum)` starts at the imported floor of
that orientation. Parity can leave gaps, so starting at zero and then
taking the maximum with an imported floor would lose information.
The negative scores above certify exclusions at specific X. A
nonnegative score is only a necessary test. The files in
`pure_neighbourhoods/five` provide the separate C++ replays of the
two imported small-cap results. Neither the finite catalogues nor the
graph arguments here are formalised in Lean.

Running `lean Zero.lean` under Lean 4.33.1 verifies the arithmetic
contradiction for the safe ten-set, the local debit identity and refund,
and the strict endpoint inequality given the three replayed floors.
The four axiom reports use only propext, Classical.choice and Quot.sound.
