# Blocking every pair in a prescribed induced subgraph

**Paper theorem.** Given any finite nonempty $K_4$-free $F$ on $k$ vertices,
there is a $K_4$-free graph $G$ on $21(k+1)$ vertices with an induced
copy of $F$ and exact safe cap $C=10(k+1)$ such that

* after deleting **any** $D\subseteq V(F)$, the intrinsically marked
  $G-D$ is blocked at $C$. Every independent row in the entire remainder
  misses an intrinsic safe $C$-set. For nonempty $D$ not even the first
  new bare site is possible, whatever the graph planned for the others.
* All seed vertices lie in triangles. A bare pair replacement **does**
  work on another pair meeting a triangle. There is also a one-site
  descent elsewhere.
* A good signing exists for $G$ exactly when one exists for $F$.

Thus one may prescribe a triangle with all three singles and all three
pairs blocked or a nonadjacent pair with a common neighbour. For both
at once take a triangle $xyz$ with a fourth vertex $s$ joined only to
$z$ in the seed. The edge $xy$ has exactly one triangle, and $x,s$ are
nonadjacent with a common neighbour. This example has order 105 and
cap 50. The theorem also transfers noncolourability from **any** such
seed without needing a specific noncolourable example.

## The rooted group

Use five disjoint copies of $K_{2,2}$ indexed cyclically. In each block
write the shores as $\{l_i,l'_i\},\{r_i,r'_i\}$. Add the two pentagons
on the unprimed $l_i$ and on the unprimed $r_i$ in this cyclic order.
Call the ten unprimed points designated. Join a root $t$ to all of them.
The graph off the root is triangle-free. The graph on designated points
is a pentagonal prism. This uses the two tracks of
[32 §2](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md)
with a four-point block and a different requirement on surviving marks.

In each block the three edges of the path $l_i,r'_i,l'_i,r_i$ are
bare. Thus at most two points per block are safe. If $t$ is present,
a two-point choice cannot be the designated pair because it makes a
triangle with $t$. The only remaining two-point choices are full shores.
A full shore in every block would require alternating the choices around
the odd cycle, since like successive choices make a track triangle
with $t$. So the group including its root contributes at most ten.
Conversely, without the root any choice of one full shore per block is
safe as long as all track edges remain marked. Any independent row
meets at most one shore per block by the complete join. Thus we can
make this choice disjoint from the row.

## Protecting the marks under deletion

Use one group for each vertex of $F$ as its root and one more group
rooted at a new helper $h$. Add $F$ on the seed roots, and join $h$ to
all designated points of every seed group. There are no other edges.
In particular $h$ sees no seed root. A clique involving a block point
can have at most two block points and at most one root. Any two seed
roots have no common block neighbour, so the only other triangles
are internal to $F$. This proves $K_4$-freeness. The three bare path
edges of every block stay bare. The group upper bounds still apply
by charging each root to its own group, even if $h$ sees other groups.
A deleted root only makes that group's bound easier.

After any seed deletions the helper still marks **all** the track
edges. Every choice of full shores with no roots is intrinsically safe,
and it has size $10(k+1)$. Given an arbitrary independent row, in each
block choose a shore it misses. This gives a disjoint top simultaneously
across the groups. This is an explicit witness rule over the entire
domain, including rows with surviving roots. No search or restricted
row catalogue is involved.

A signing restricts to one on $F$ because no seed edge gains a new
triangle. Conversely keep the seed signing and give all root-to-block
edges one sign and all marked block-to-block or within-block edges
the other. Every triangle outside $F$ is split.

## Why the scope matters

Choose a seed root $x$ and a designated $l_i$ in its group. They lie
on a triangle. In $H=G-x-l_i$ the damaged block is the bare path
$r_i,l'_i,r'_i$. The other blocks still have bound two, and every
other group still has bound ten with its own root. So any intrinsic
$C$-set of $H$ contains **both** $r_i,r'_i$. Take singleton rows
$\{r_i\},\{r'_i\}$ and join the new sites. This verifies the full pair
criterion. For a single descent take just $l_i$ in $G$. Its marked
link has the two nonadjacent centres $x,h$ on one shore and
$r_i,l_{i-1},l_{i+1}$ on the other, with all cross edges. Use either
shore plus the old bare neighbour $r'_i$.

Consequently the example cannot be minimum-marked. Also
$3C-1\ge |G|$ by the elementary gluing bound in [Tight §4](Tight.md),
so the unrestricted comparison here is immediate.
