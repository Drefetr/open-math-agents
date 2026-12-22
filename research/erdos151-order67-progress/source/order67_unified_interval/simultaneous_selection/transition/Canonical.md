# A minimum signing and the origin of its pure vertices

Use BeforeCompletion.md. Fix the changed edge set and minimize the
number of positive edits over all valid signs on it. Reversing all
signs shows that the sum of n−p is nonnegative. Here p and n count
positive and negative incident edits. Write h for retained marked
degree, b for signed bare degree, h₀=h+p+n and b₀=b−p. This choice
preserves the retained marked graph. Its H is measured before any
diameter completion.

In this choice **at least 14 of the original 33 highs become or remain
pure with b≥10, including at least eight with b≥11**. There were at
least 15 original vertices with b₀≥8, including at least ten with b₀≥9.
The thresholds on b and b₀ need not be attained by the same sets.

| H | 33 | 34 | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| b₀≥6 and b≥10 |18|17|16|15|15|15|15|14|14|15|15|
| b₀≥6 and b≥11 |14|14|13|12|12|11|10|9|9|8|8|
| b≥12 |4|3|2|1|0|0|0|0|0|0|0|
| Sum of (b−11)₊ |8|6|3|1|0|0|0|0|0|0|0|
| b₀≥9 |11|11|10|10|10|10|10|10|10|10|12|
| b₀≥8 |15|15|15|15|15|15|15|15|15|15|16|

## Local reorientations

Every positive edit must be the unique positive in some triangle,
else it can be flipped. At a signed pure x all original marked spokes
are edited. The link on these h₀ positions is triangle-free. If it
is bipartite, recolour its spokes oppositely across every link edge,
making the smaller part positive in each component. This preserves
validity regardless of the chords. Thus p≤n, in particular for h₀≤4.
Every positive spoke meets a negative position in the link, by its
unique-positive triangle. Consequently n=0 forces p=0, and n=1
forces a bipartite star and p≤1.

It follows that **the signed pure thirteens are exactly the original
bare thirteens**. Every signed pure twelve has b₀≥11, and any altered
one has b₀=11 and h₀=2. Thus the third table row also bounds the
number of original b₀≥11 vertices from below, and the fourth bounds
the original sum of (b₀−10)₊ from below.

If a pure x has n=2 and p≥4, there must be a retained link chord.
Indeed let u,v be the negative positions. Partition the positives
into U,V,C according as they see only u, only v, or both. Each class
is independent, and C misses U and V. If uv is present, or any class
is empty, the link is bipartite. Otherwise suppose there is no retained
chord. Each member of V has a negative chord to v by the unique-positive
condition. Make u,v positive, C and U negative, and keep V positive.
This works on every triangle and uses only 2+|V| positive spokes.
Interchange U and V as well. Then |C|+max(|U|,|V|)≤2, forcing p≤3.
A retained chord at a pure x necessarily joins a positive and a
negative spoke, both with mixed endpoints.

## Two incidence bounds

Let B consist of signed pure vertices with 0<h₀≤4 and p=n. Their
original links have balanced bipartite components by the smaller-part
test. At each such vertex either bipartition orientation on each
component is feasible at unchanged total cost. In particular any chosen
negative spoke can become positive. At a vertex y write t for the number
of negative neighbours in B. Any independent subset of these neighbours
in the original link at y allows simultaneous such switches, since no
triangle meets two of their centres. Their effect at y is to change
those negative spokes to positive while retaining a minimum signing.

Sum t over y to get the sum of n on B. For pure y use the following
allowances.

* At h₀≤4, switching the larger part of the t positions gives
  t≤2(⌊h₀/2⌋−p).
* At h₀=5, the allowances at n=2,3 are 0,2 respectively. One switch
  in the first case, or two independent switches in the second,
  would leave n=1. Three positions always include two nonadjacent ones.
* At h₀≥6 the allowances at n=2,3,4 are −4,0,2 respectively. At n=2,
  t=0 and there is a retained chord. At n=3 with t>0 or n=4 with t>2,
  switch one or two independent neighbours to reach n=2 and force a
  retained chord. The retained graph and the original link are fixed,
  so the chord exists in the initial minimum signing as well. In all
  these cases the allowance falls short of t by at most four.
* In all remaining pure cases allow n.

Each shortfall can be paid by four times a positive incidence at the
mixed endpoint of a retained-chord witness. Different pure y use
different incidences. At mixed vertices allow n+4p, covering
both their own t and these shortfalls.

Let F be the pure vertices with h₀=5 and n=2. Their links are
nonbipartite, hence five-cycles. No chord in such a cycle is positive.
If one were, alternate spoke colours along the other four edges with
both endpoints of that chord negative. This uses only two positives.
The two negative positions in the current cycle are nonadjacent
because a chord joining them would need to be positive. Thus each
negative position sees two positive positions.

For a negative edge from F to a pure y, these two other positions
are also negative neighbours of y, since the chords are nonpositive
and y is pure. Hence n at y is at least three. When n=3 there can be
only one such neighbour from F, since each needs degree two among
the three negative positions and that link has no triangle. The
number of negative neighbours in F is therefore bounded by 0 for
pure n≤2, by 1 for pure n=3, and by n otherwise. Sum to cover the
sum of n on F.

## Replay

Run `python3 -B Canonical.py` alongside BeforeCompletion.py. The
checker takes the signed columns and ranges over the splits p,n
with 0≤p≤b, 0≤n≤13−b−h, h₀≠1 and the local smaller-part restrictions.
It appends the original high indicator, n−p, the F allowance minus
n on F, and the B allowance minus n on B. The first sums to 33 and
the others have nonnegative sums. The six objectives in table order
are the six rightmost fields of Canonical.csv. Every price in
Canonical.json is verified on all 8,011 columns before applying it
to the same 3,978 conditional rows as BeforeCompletion.py. Use
`--write` to regenerate the CSV. This calculation concerns a minimum
signing and makes no assertion of existence for any row.
