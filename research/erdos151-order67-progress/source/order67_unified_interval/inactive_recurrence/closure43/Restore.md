# Contact bounds for a safe exterior eight

Let the ambient graph be $K_4$-free, with no safe set of size 14. A safe
set contains no ambient bare edge and no triangle. Let $C$ induce no ambient
bare edge and have internal maximum degree at most $d$, where $d$ is
10, 11 or 12. Let $Y$ be **any safe eight** outside $C$. Count all contacts, bare
or marked, between $C$ and $Y$. Write

- $w$ for their number,
- $c$ for the number of vertices of $C$ reached,
- $z=|C|-c$ for the number unreached,
- $P$ for the number of vertices of $C$ having exactly one neighbour in
  $Y$. These are the private vertices and their unique neighbours are
  their labels.

The following bounds use no critical catalogue, degree distribution or
assumption on the individual contact counts of the eight labels.

| $z$ | Necessary conditions |
|---|---|
| $\ge10$ | impossible |
| $9$ | $P\le10$, all private contacts bare |
| $8$ | $P\le d+4$, all private contacts bare if $P\ge12$ |
| $7$ | all private contacts bare if $P\ge d+6$ |

Since $w\ge 2c-P$ and $w\ge c$, the resulting incidence bounds are

| $\lvert C\rvert$ | $d$ | $z=9$ | $z=8$ | $z\le7$ | uniform minimum |
|---:|---:|---:|---:|---:|---:|
| 24 | 10 | 20 | 18 | 17 | 17 |
| 24 | 11 | 20 | 17 | 17 | 17 |
| 24 | 12 | 20 | 16 | 17 | 16 |
| 25 | 10 | 22 | 20 | 18 | 18 |
| 25 | 11 | 22 | 19 | 18 | 18 |
| 25 | 12 | 22 | 18 | 18 | 18 |

At the uniform minimum all contacts have distinct endpoints in $C$
and are bare for the 25-vertex cases with $d\le11$ and the 24-vertex
degree-ten case. At 25 vertices with $d=12$ equality also allows $z=8$,
with sixteen private bare contacts and one vertex meeting two labels.
If both of its contacts are marked, those labels must be adjacent.
For example, on 25 vertices, seven exterior vertices with at most two
contacts each together with one having at most three cannot form a safe
eight. This also applies to independent eights in any comparison graph
whose independent sets are safe.

## Restoration test

Start with the $z$ unreached vertices and optionally add private vertices
whose contacts are marked, choosing an independent subset at each label.
Call the resulting set $Z$. Then $Z$ cannot contain a triangle-free six.
Otherwise those six and $Y$ are safe. A triangle through a label would
need adjacent chosen vertices with that label, and no vertex in $Z$
meets two labels.

Suppose the remaining private vertices are independent within each label
group. This holds immediately if all private contacts are bare. More
generally the argument works with any independent subset from each
remaining group. Dropping $i$ labels from $Y$ and restoring the
corresponding private groups to $Z$ cannot yield a triangle-free
$(6+i)$-set inside this enlarged part of $C$. Such a set together with
the retained labels would be safe by the same reasoning.

The exact finite check below proves these statements for at most eight
independent groups subject to this restoration test.

| $n=\lvert Z\rvert$ | maximum group size allowed by the test | upper bound on total group size |
|---|---:|---:|
| 10 | no base graph | impossible |
| 9 | 2 | 10 |
| 8 | 3 | $d+4$ |

For $n>10$, restrict to ten vertices. In particular $z\le9$.

## Treating marked private contacts

For $z=9$, even one marked private contact would permit a move to
$n=10$. Hence every private group is independent and $P\le10$.

For $z=8$, move one marked private vertex $x$ if one exists. Every
other marked private vertex must have the same label and be adjacent to
$x$, or a second move is possible. They form an independent set since an
edge between two of them together with $x$ and their label gives a
$K_4$. A private vertex with a bare contact cannot be adjacent to any
other private vertex with its label. Thus all remaining groups are
independent and $P-1\le10$. With no such move, the bound at $n=8$
applies directly.

For $z=7$ and $P\ge d+6$, make the maximum number of simultaneous moves.
At most two are possible. If just one is possible, the preceding
independence argument gives $P-1\le d+4$, a contradiction. If there
are two moves, at most five private vertices have marked contacts. Indeed each marked group lies in a
triangle-free neighbourhood and the sum of the independence numbers of
these groups is two. A single group of independence number two has at
most five vertices by $R(3,3)=6$, and two groups of independence number
one have at most four vertices together. Thus at least eleven private
vertices have bare contacts, contradicting the bound at $n=9$.

At $z=8$ and $P\ge12$, all private contacts are bare. A vertex
meeting exactly two nonadjacent labels by marked edges could move to
$Z$ on its own, since neither edge creates a triangle with the labels.
The same restoration test would then bound $P$ by ten at $n=9$. This
explains the extra condition at equality for $d=12$ on 25 vertices.

## Exact check

Run from the directory containing this file.

```sh
g++ -std=c++17 -Wall -Wextra -Werror -O2 Restore.cpp -o restore
./restore > replay.txt
diff -u Restore.txt replay.txt
```

The program has no external data or solver dependencies. It enumerates
$K_4$-free graphs with no triangle-free six on up to ten vertices, each
time adjoining a vertex of maximum degree. Deleting a maximum-degree
vertex proves completeness. When adding a vertex, its neighbourhood must
be triangle-free and intersect every triangle-free five in an edge.
These are exactly the new forbidden-subgraph tests. A labelling is
discarded only after an explicit isomorphism check. At orders 8, 9 and
10 there are 75, 3 and 0 bases respectively.

For each base $G$ of order 8 or 9 the possible neighbourhoods in $Z$ of
a private vertex are the triangle-free masks. A mask *misses* a set if
its intersection with the set is independent.

1. For each $j$ vertices of one independent group, $j=2,3,4$, no
   triangle-free $(7-j)$-set may be missed by all their masks. Such
   a set would extend to a triangle-free seven after dropping one
   label. Apply this test to every pair and triple. For a fourth mask,
   just the pair tests, first triple test and four-mask test already
   exclude all choices. Repeated masks are allowed. There are 19,794
   pairs and 24 triples across order-eight bases and 37 pairs and
   no triples across order-nine bases.
2. Consider two pairs from distinct groups and a triangle-free four
   missed by all four masks. After dropping the two labels, the eight
   vertices must contain a triangle. It must use a cross edge between
   the pairs and a vertex in the four common to its endpoints' masks.
   Such a cross edge is possible only when the intersection of those
   two masks is independent, by $K_4$-freeness. The program takes the
   union of these intersections over all eligible cross edges. Each
   missed four must meet this union. This necessary test permits
   different witness edges for different fours.
3. To violate the group-size bound let the target be $T=11$ at $n=9$
   and $T=d+5$ at $n=8$. With $k$ triple groups there must be at least
   $\max(0,T-8-2k)$ double groups, since there are at most eight labels.
   Skip a count if the required groups exceed eight labels. Otherwise
   enumerate multisets of triples, then exactly that many doubles,
   allowing repetition. Ignore singles, extra doubles and compatibility
   between triples. Test all pairs of doubles, and each double against
   every two members of each triple, by step 2. Every selected mask
   uses one unit at each vertex in it, with capacity $d-\deg_G(v)$.
   Double groups are ordered by nondecreasing sum of mask sizes, so
   the remaining count times the current cost is a valid lower bound
   on remaining capacity use if this double is selected next.

The relaxed test finds no multiset meeting either target. Only the
one-label and two-label restoration conditions are needed.
