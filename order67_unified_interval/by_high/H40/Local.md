# Moving low vertices into the private groups

Let A be the 27 lows, Y the 40 highs and Q the spanning minimal
noncolourable witness of size 126. Assume that the induced marked
edges on A are exactly Q, that **all crossings are bare** and that
there is no bare edge in A. Low degree slack is allowed.
Use the Round 17 conclusions that the degrees of Q lie in 8 through
11. Everything in this note is outside Lean.

Fix x of Q-degree d. Use S = N_Q(x), T = A outside S and x. Let
t be the number of Q-edges of S, s the sum of Q-degrees minus
eight per member of S, and n_i the number of i-neighbours. Each
spoke belongs to at least two triangles in Q by edge criticality.
Hence the link has minimum degree two and t ≥ d+1. Indeed equality
t=d would give disjoint cycles. On each use alternating spoke
colours, with one uncut edge on an odd cycle and the orientation
chosen to avoid its colour, restoring x.

For y in T let c_y count its Q-neighbours in S. Double counting gives

    L = Σ_T (4−c_y) = 4(26−d) − 7d − s + 2t.

Call y in T free if its neighbours in S are independent. Otherwise
call it weak if c_y ≤ 3. A weak y admits a pivot a among its
neighbours in S whose deletion makes the others independent, since
S is triangle-free. For c_y = 2 either endpoint is a pivot. Each
weak position contributes at most two to L.

## Adding lows to the exterior comparison

Use [Coverage](../../inactive_recurrence/Coverage.md) on S. Let q
count reached highs, z=40−q the unreached, w the coverage clipped
at two and P the singles. Thus

    q ≤ w ≤ 5d−s,   P=2q−w.

Start with the unreached highs W and the group of private singles
at each anchor a in S. We can put free lows in W and weak lows in
their pivot's private group. Require the moved lows to induce a
triangle-free graph in the host and to be independent within any
one group. Every weak low misses the old private members at its
pivot by bareness. On the highs take all bare edges and one colour
of a good colouring of inherited marked edges, which exists since
Y has no witness. Add all edges among the moved lows and all edges
between them and Y. This comparison is triangle-free since crossings
are bare. Any independent set on W and i groups extends safely by
the other d−i anchors. Indeed no bare edge is created and a moved
low's remaining neighbours in S are independent. These are the
hypotheses of the historical private-group bounds. Group sizes are
at most 14−d by taking a single group, hence at most five for d ≥ 9.

For d≥9 write B_d(z) for the cap, using d min(5,14−d) at smaller unlisted indices.

| d | maximum z | caps in decreasing z, then constant |
|---:|---:|---|
|9|13|18,26,30,45|
|10|8|24,30,33,35,40|
|11|5|22,26,33|

With f free and h weak lows added we therefore require

    z+f ≤ maximum z,   P+h ≤ B_d(z+f).

Any free and weak pair can be added, as can any two free lows.
Any three weak lows allow two additions. Either some pair is
nonadjacent or they form a triangle with at least two different
assigned pivots by K₄-freeness.

Any six weak lows allow three additions. Assign each a pivot. A
nonadjacent pair in one class works with any low of another class.
If all six have the same pivot, its triangle-free link gives an
independent triple by R(3,3) ≤ 6. Otherwise, in the absence of
the indicated pair, each class is a clique of size at most two.
Four classes give a nontriangle transversal of three by K₄-freeness.
With three classes of size two some transversal is not a triangle,
since otherwise the six form a clique.

## First restrictions

Before adding any lows, minimising max(q,2q−B_d(40−q)) over the
allowed q gives w ≥ 29 at nine and w ≥ 35 at ten. Thus s≤16 and
s≤15 respectively.

* At d=9, s=16 forces q=w=29. No free addition is possible and
  at most one weak addition fits. Yet L=2t−11 ≥ 9 forces at
  least five weak lows, allowing two.
* At d=10, s=15 forces w=35, q=34 or 35. Neither type can be
  added and L=2t−21 is positive.
* At d=10, s=14 and t ≥ 13 we have w ≤ 36, 33 ≤ q ≤ 36.
  No free addition fits. Since L=2t−20 ≥ 6, two weak additions
  must fit. Only q=w=36 allows this. All 36 contacts are singles,
  with no slack on S. An eight would have five private contacts,
  exceeding four. Hence n8=0.

## Charging pivots after deleting an anchor

Write g_a for the size of the private group at a and ℓ_a for the
number of weak lows admitting pivot a. When no free low exists,

    L ≤ Σ ℓ_a,

because c_y=2 has two pivots. The candidates at a lie in its
triangle-free link. Any independent subset joins its group. Thus
for r_a=14−d−g_a equal to 0,1,2,3 respectively we have
ℓ_a ≤ 0,2,5,8 by triangle-freeness and R(3,3)≤6, R(3,4)≤9. For the latter,
split at a vertex of degree at least four or at most two, since a cubic
graph on nine vertices is impossible.

For d=10, drop a and apply the comparison at d−1. The g_a
old private members join W. Put **all** ℓ_a candidates there too.
They are triangle-free, with independent remaining anchor hits.
Other old groups persist, so

    P−g_a ≤ B_{d−1}(40−q+g_a+ℓ_a).

The argument of this cap must also obey the corresponding maximum.
Any new private singles created by removing a can be ignored.

At ten with q=36 and P ≥ 34, g_a ≤ 4 and B_9(11)=30. Whenever
g_a ≤ 2 we therefore have ℓ_a ≤ 6−g_a. Combining with the direct
bounds at g_a=3,4 gives ℓ_a ≤ 2r_a throughout. In particular for
s=14, t ≥ 13 we have 2t−20 ≤ 2(40−36), hence t ≤ 14.

## Larger links at ten and eleven

At d=10 suppose s=13, t ≥ 15. Then w ≤ 37 and L=2t−6−s ≥ 11. A free low could join any group all of whose members it misses,
even without seeing that anchor. Since it misses at least five
groups (it has at most five exterior neighbours), Σ r_a=40−P would be at least five. Thus q ≤ 36 if a free
low exists. Then the caps permit at most one free addition and
at most one weak addition alongside it. But after one free low
at least four weak positions remain by L, giving a nonadjacent
pair to add with that low. Thus no low is free.

For s=13 there are at least six weak lows, permitting three
additions. Thus the caps at q ≤ 35
are insufficient and q ≥ 36. At q=36, the pivot bound yields

    L ≤ 2(40−P) ≤ 2(40−72+w) ≤ 10.

At q ≥ 37 we have Σ r_a ≤ 40−74+w ≤ 3 and L ≤ 3 Σ r_a ≤ 9.
Both cases are impossible, so s=13 implies t ≤ 14.

At d=11 with s ≥ 10 we have w ≤ 45 and q ≥ 37. Thus
Σ r_a=33−P ≤ 14−s ≤ 4. A free low misses every member of at least
six groups, each needing spare capacity as above, impossible.
Even at r_a=4 we have ℓ_a ≤ 3r_a since a sees x and at least
two neighbours in S, leaving at most eight in T. We obtain 2t−17−s ≤ 3(14−s), so t+s ≤ 29.
