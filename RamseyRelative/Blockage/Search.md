# A common obstruction on 22 vertices

There is a K₄-free graph of safe cap seven with a good signing and
a common root $v$ of degree three in each side for which **neither
side admits any replacement of $v$ by two vertices keeping the
old graph off $v$ fixed**. This includes both choices for the edge
between the new vertices. In fact a single old edge change suffices
on both signs, even with identical new neighbourhoods.

## 1. The host

Use vertices $0,\ldots,21$, with $v=21$, $p=20$,
$R=\{0,1\}$, $B=\{2,3\}$, $W=R\cup B$, and six guards
$E=\{14,\ldots,19\}$. The exterior $P$ is $4,\ldots,19$.
Join $p$ exactly to $v$ and the guards. Join $v$ also to all of $W$.
The link on $W$ is the complete bipartite graph between the shores.
Give $03,12$ and the spokes into $R$ red, and $02,13$ and the
spokes into $B$ blue. Here $03$ means the pair $\{0,3\}$.
The remaining edges are specified by this table.

| Vertex | Larger bare neighbours below 14 | Guard neighbours |
| ---: | --- | --- |
| 0 | 5, 12 | 14 |
| 1 | 7, 10, 11 | 15 |
| 2 | 8, 9, 13 | 16 |
| 3 | 4, 9 | 17 |
| 4 | 6, 11 | 14, 16 |
| 5 | – | 15, 16, 17, 18, 19 |
| 6 | 9, 10 | 19 |
| 7 | 13 | 14, 16, 19 |
| 8 | 12 | 14, 17, 18, 19 |
| 9 | – | 14, 15, 18 |
| 10 | 13 | 14, 18 |
| 11 | 12 | 17, 18 |
| 12 | – | 15, 16 |
| 13 | – | 15, 17 |

The only triangles are $vrs$ for $r\in R,s\in B$. This verifies
the bare status of every table edge and every edge at $p$, K₄-freeness
and the good signing. Let $K$ denote the graph off $v$ on the sign
under discussion. It keeps every bare edge off $v$ and its two
link edges. Interchanging the spoke colours leaves both $K$'s unchanged.

## 2. Safe cap

Let $Z\subseteq\{0,\ldots,13\}$ avoid the bare edges of the
middle column. Let $D(Z)$ be the union of its guard rows. Call $Z$
mixed if it meets both shores. A short enumeration gives the table
below. Start with the empty set. At step $i$ keep every current set
and also adjoin $i$ to each set missing all its earlier bare neighbours.

| Size of $Z$ | Number of sets | Fewest guards touched without mixing | Fewest guards touched when mixed |
| ---: | ---: | ---: | ---: |
| 0 | 1 | 0 | – |
| 1 | 14 | 1 | – |
| 2 | 73 | 2 | 2 |
| 3 | 179 | 3 | 2 |
| 4 | 215 | 4 | 3 |
| 5 | 120 | 5 | 4 |
| 6 | 25 | 6 | 5 |
| Larger | 0 | – | – |

A safe set through $p$ has size at most $1+|Z|$. Off $p$ we can
add at most $6-|D(Z)|$ guards. We can add $v$ only without mixing.
The table bounds both totals by seven, with equality for
$\{v\}\cup E$. The replay also computes safety directly from the
host, finding 4,693 safe sets including the empty set.

## 3. Why no pair works

Call an independent set of $K$ a star if it meets every independent
seven-set. Each new vertex must have a star for its old neighbourhood.
An internal edge in that neighbourhood makes a triangle, and a missed
seven-set can take the new vertex. **Every star on both signs contains
$p$.** Consequently two adjacent new vertices would make a triangle
with $p$. Two nonadjacent new vertices could both join $E$, since a
star containing $p$ misses every guard. This gives eight independent
vertices.

Here is a small certificate of the bold claim. For each side take
the nine independent seven-sets listed in order. Encode a set $T$
by the hexadecimal value of $\sum_{i\in T}2^i$. For instance
`102313` is $\{0,1,4,8,9,13,p\}$.

| Step | Red set | Red count | Blue set | Blue count |
| ---: | --- | ---: | --- | ---: |
| 1 | `102313` | 6 | `100791` | 6 |
| 2 | `103232` | 5 | `102313` | 4 |
| 3 | `05604a` | 6 | `018949` | 5 |
| 4 | `00706a` | 5 | `102968` | 7 |
| 5 | `0680c5` | 10 | `102332` | 5 |
| 6 | `0e8015` | 6 | `1014b4` | 8 |
| 7 | `100f81` | 4 | `1010ec` | 5 |
| 8 | `1014ac` | 2 | `0e5006` | 1 |
| 9 | `102968` | 0 | `098c09` | 0 |

The counts are the numbers of inclusion-minimal independent sets
avoiding $p$ that meet the sets seen so far. Start with just the
empty set. For the next $T$, keep any current set $S$ meeting it.
Replace each other $S$ by all $S\cup\{x\}$ for
$x\in T\setminus\{p\}$ with no neighbour in $S$. Remove duplicates
and strict supersets. This is exact by induction. Any admissible
transversal contains one of the preceding minimal sets and, if that
one misses $T$, contains a permissible extra $x$. The zeroes in
the last row exclude even a transversal of these nine sets.

## 4. Which trace settles the test

Use the [exact pair test](../Alternating/Pair.md) with $C=7$.
On each sign $K$ has 28 independent seven-sets. The table starts
with all independent sets in $K$ avoiding $p$ and tests them against
seven-sets $T$ with $|T\cap P|$ at least the cutoff. Survivor columns
record how many of the two shores are met by the prospective star.

| Sign | Cutoff | Seven-sets tested | Neither shore | One shore | Both shores |
| --- | ---: | ---: | ---: | ---: | ---: |
| Red | 6 | 3 | 331 | 554 | 78 |
| Red | 5 | 21 | 0 | 18 | 0 |
| Red | 4 | 28 | 0 | 0 | 0 |
| Blue | 6 | 3 | 331 | 554 | 62 |
| Blue | 5 | 20 | 0 | 24 | 0 |
| Blue | 4 | 28 | 0 | 0 | 0 |

At cutoff five both signs have the same five maximal survivors,
$$
 A=\{0,1,4,8,9,13\},\qquad
 B_{ij}=\{2,3,5,7,i,j\},\quad i\in\{6,10\},\quad j\in\{11,12\}.
$$
The two tests $\{p\}\cup A$ and $\{p\}\cup B_{6,11}$ alone
then suffice. Every subset of $A$ misses the second and every
subset of a $B_{ij}$ misses the first. These tests have exterior
size $C-3$. Omitting those constraints would leave spurious
adjacent pairs by combining a survivor with $p$ and the other
shore. This concerns direct truncation of the constraints.
Here every exterior nonedge occurs in an independent five-set,
so the labelled five-sets actually determine the exterior graph.

The numbers of stars including $p$ are 72 red and 84 blue.
All 256 assignments on the marked edges were also checked. Of 82
good assignments, only the four with alternating link colours
fail to admit an adjacent pair on either sign. Thus the small
graph by itself leaves a choice of better signing.

## 5. One old edge change suffices

The following two tests work at arbitrary cap $C\ge3$. Fix
disjoint prospective neighbourhoods $A,B$ for adjacent new
vertices in a triangle-free $K$ at cap $C$.

* **Adding $xy$.** Assume $A,B$ are independent. For a nonedge
  $xy$ with no common neighbour and neither set containing both
  endpoints, the edit works exactly when every independent $C$-set
  missing either neighbourhood contains both endpoints. This
  describes precisely which independent sets the addition removes.
* **Deleting $xy$.** Assume $A$ is independent, $B$ induces the
  single edge $xy$, and each set hits every old independent $C$-set.
  Put $D=V(K)\setminus(N_K[x]\cup N_K[y])$. The edit works exactly
  when $\alpha(K[D])\le C-2$ and $\alpha(K[D\setminus A])\le C-3$.
  Indeed, every newly independent set consists of $x,y$ and an
  independent subset of $D$. The first bound prevents overflow.
  The second ensures that every new $C$-set meets $A$, since
  meeting $B$ is automatic.

Each row below works on both signs. Make the indicated change in
$K$ and join two adjacent new vertices to the indicated sets.

| Old edit | First neighbourhood | Second neighbourhood | New number of old seven-sets, red and blue |
| --- | --- | --- | --- |
| Add $\{4,13\}$ | $\{p,0,1\}$ | $\{2,3,7\}$ | 25, 25 |
| Delete $\{1,7\}$ | $\{p,2,3\}$ | $\{0,1,6,7\}$ | 33, 35 |

In each row the two neighbourhoods are disjoint and independent.
In the first row the endpoints of the added edge have no common
neighbour. The only original seven-sets missing the second
neighbourhood were $\{p\}$ joined to one of
$\{0,1,4,8,9,13\}$, $\{1,4,5,8,9,13\}$ or
$\{1,4,5,9,12,13\}$. The added edge eliminates all three.
The second row preserves the entire exterior. Both signs attain
the two deletion bounds with ranks five and four. The replay checks
both modified graphs at cap seven and both neighbourhood tests,
then checks the 23-vertex graphs directly. This is an obstruction
to fixing all old edges, compatible with unrestricted repair.

## Reproduction

Run `python3 -B RamseyRelative/Blockage/search.py` from the repository
root with Python 3.10 or later. The [script](search.py) uses the
standard library. It checks the displayed witness exhaustively,
including the reduced nine-set calculations. The witness was
found by a heuristic search varying bare edges and guard contacts.
The verification uses no search heuristic or solver assumption.
