# Two obstructions to bare replacement

## 1. A finite graph resisting every singleton and pair

On $\mathbb Z/42$ take cyclic distances
$$
 1,2,5,6,8,12,15,17.
$$
Call this graph $P$. The following are finite results certified by
[cyclic.json](cyclic.json) and [verify.py](verify.py).

* $P$ is $K_4$-free, with 336 edges and 504 triangles. Every edge
  has at least three common neighbours. Thus after **any** deletion
  of at most two vertices every surviving edge remains marked.
* $S(P)=16$, with 8,568 safe maxima in 205 translation orbits.
  For each $D$ of size one or two and **every** independent
  $A\subseteq V(P)-D$ there are at least three safe 16-sets avoiding
  $D\cup A$. They are intrinsic in $P-D$ by the preceding point.
  The minimum is exactly three for a pair at distance two. For a
  singleton the minimum is 135. Thus no first bare row works, even
  with arbitrary new contacts.
* Every nonempty change of at most **two unordered pairs** in $P$
  violates $K_4$-freeness or raises the safe cap. These changes are
  in $P$ itself. This is a different operation from changing two
  old pairs of a signed triangle-free side and adding vertices.
* The sign with lengths $2,5,8,12$ and its complement split all
  triangles. Thus $P$ has an unrestricted comparison. In particular
  it is far from globally minimal in marked edges.

### What is checked

Bit $v$ of a hexadecimal integer means vertex $v$, starting at bit
zero. The input lists the smallest rotation of each maximum and
one 17-set per deleted edge length. The verifier builds edges and
triangles directly from the distance rule. It checks common neighbours
are independent and checks the signing on every triangle.

The upper bound uses no supplied maximum to prune. By translation
it suffices to consider sets through zero. At an increasing prefix
the candidates are the later vertices which extend it individually.
On adding $v$, remove precisely the common neighbours of $v$ and
each earlier neighbour of $v$. These are exactly the new triangle
conflicts. Stop a branch only if too few candidates remain to reach
16, or on reaching 16, when the verifier requires no further candidate.
A 17-set would violate that check at its first 16 points. The verifier
also checks the orbit representatives directly for size and triangles
and matches their expansion through zero against this enumeration.

Every deletion is a translate of $\{0,d\}$ for $0\le d\le21$,
including $d=0$ for a singleton. In each remainder the verifier
generates **every** independent subset once by increasing labels and
removing neighbours of each chosen point. The current prefix counts
as a row, even when further choices exist. Intersect the bit masks of
certified maxima omitting each deleted or chosen point. The resulting
mask must be nonempty for each row. [Replay.txt](Replay.txt) records
the number of residual maxima, the number of rows and the minimum
number missed for every distance. Thus the negative result covers
all possible row choices. Neither the exploratory search over cyclic
graphs nor its choices of maximal rows are needed for replay.

For an addition at distance $d$ the common neighbours of $0,d$
contain two vertex-disjoint edges. They give two $K_4$'s sharing
only the added edge, so one other erasure cannot destroy both.
For an erasure at an original edge the listed 17-set has all its
triangles through that edge. After at most two edge erasures any
remaining edge still has a triangle, since each erasure can cost
a fixed surviving edge at most one of its three or more witnesses.
Thus the 17-set is intrinsically safe after either one or two
erasures. This proves the edit statement, including mixed edits.

## 2. Reproduction

Run from the repository root with Bash, GNU timeout, diff and
standard-library Python 3.10 or later. The only data input is
[cyclic.json](cyclic.json). The checked output is [Replay.txt](Replay.txt).
The recorded run used Python 3.12.16, one process, 256 MiB virtual
memory, 30 CPU seconds and 60 wall seconds. It took about 2.3 seconds
wall time. A failed comparison, exception or timeout is not a result.

~~~bash
set -euo pipefail
d=RamseyRelative/Parallel/38-exchange
(ulimit -v 262144 -t 30; timeout 60 python3 -B "$d/verify.py") |
  diff -u "$d/Replay.txt" -
~~~

No solver, search trace, imported proof or numerical Ramsey value is
trusted. These checks are exhaustive and finite. No kernel verification is claimed.
The family construction in [report 38 §4](README.md) is a paper
deduction using this finite premise. The next example is independent
of it.

## 3. A private edge on a specified triangle, on paper

There is a $K_4$-free graph of order 50 and cap 23 with a triangle
$rst$ such that $rt$ lies only on this triangle and deleting this
**edge** raises the cap to 24. Nevertheless **every** nonempty subset
of $\{r,s,t\}$ fails as a deletion for bare replacement. This example
concerns the specified triangle only.

Use a graph $W$ consisting of two pentagons meeting in precisely
one vertex, the pivot. Pair it with a disjoint isomorphic copy $Z$
by the nine corresponding matching edges. Call this a module.

* Take one module for $(r,s)$ and one for $(s,t)$. In each join the
  first named vertex to the first pentagon of $W$ and the second
  to the second pentagon of $W$. In particular both see its pivot.
* Take an additional single pentagon $W_0$ paired in the same way
  to a pentagon $Z_0$. Add a vertex $h$ joined to all three $W$ parts
  including $W_0$, with no core neighbours. Include the triangle
  $rst$ and no other edges.

There are $3+2\cdot18+10+1=50$ vertices. Each $W$ part is triangle-free.
Two core vertices have at most one common point there, and $h$ sees
no core point. The $Z$ parts have triangle-free neighbourhoods and
their edges and the matchings are bare. These facts exclude $K_4$.
All $W$ edges are marked via $h$. The edge $rt$ has only witness $s$,
whereas $rs,st$ also have their respective pivots.

In a safe set each paired pentagon contributes at most five. When
a vertex seeing the whole $W$ pentagon is taken, equality is
impossible. One point per pair would partition an odd cycle into
two independent sets, since the chosen $W$ points cannot form an
edge under the chosen vertex and the $Z$ edges are bare. Thus
$W_0,Z_0,h$ together contribute at most five. Each module contributes
at most nine and loses at least one if either assigned core vertex
is taken. One chosen core point costs at least one, any two cost
at least two across the two modules, and three are forbidden.
The cap is therefore at most 23, attained by taking all $W$ parts.

After erasing $rt$, take the three core points, the five points
of $W_0$ and eight points in each module. Omit each pivot pair
completely. On each remaining four-vertex path alternate the
choices between $W$ and $Z$, one per matched pair. The only shared
core contacts in the modules were the omitted pivots. All used
spokes still have cycle witnesses in the graph, and $rs,st$
retain their pivot witnesses. This is a safe 24-set. Removing
$r$ from any safe set of the edited graph leaves a safe set of
the original graph, so the new cap is exactly 24.

Finally delete any nonempty subset of $r,s,t$ and choose **any**
independent row in the remainder. On every matching pair take the
$Z$ point if the row takes its $W$ point, and the $W$ point otherwise.
This misses the row by independence on matching edges. The chosen
$Z$ points are independent because the row's $W$ points are.
All chosen $W$ edges are still marked via the surviving $h$.
Taking no core point or $h$ gives an intrinsic safe 23-set missing
the row. Even the first new bare vertex fails. There is no assertion
of global minimality or failure at all other pairs.
