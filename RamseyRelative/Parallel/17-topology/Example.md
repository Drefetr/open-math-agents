# A signed example with two different blocked contacts on each side

In one host, $p$ has just two exterior neighbours $60,61$, both bare.
The following table gives actual nears missing the indicated pair.
The construction below specifies all their labels. The blockers are
$J$-neighbours of the sole hit in the two rows of the missing pair,
respectively.

| Sign | Missing pair | Sole hit | Blockers |
|---|---|---|---|
| + | 2,4 | 60 | 30,52 |
| + | 3,5 | 61 | 10,19 |
| − | 2,5 | 60 | 16,47 |
| − | 3,4 | 61 | 18,10 |

Consequently (2) of the [README](README.md) holds for all four pairs.
Both contacts are indispensable if the middle row must be a subset
of $E$ hitting the original missing-pair nears. Both signs nevertheless
admit the two-colour packing in 06, for **every** repeated anchor.
All four outside regions have bipartite transversals and none has
an independent transversal.

This is a finite construction with an analytic cap proof using small
enumerated premises. [input.json](input.json) and [example.py](example.py)
specify every vertex, edge and mark. All labels are terminal. The size
comes from making the four near witnesses coexist. It is not an endpoint
bound or a minimality claim.

## 1. Finite input

Use the first 60 labels of
[09 at its pinned commit](https://github.com/Drefetr/open-math-agents/tree/7bca6a1eb35ead938605ba9eef7597aac4001dd2/RamseyRelative/Parallel/09-search)
(`compact.py`, with the isolated edge 60–61 removed). The old graph
is completely specified again in `edges`. The bare edges and the two
signs are separate arrays of unordered pairs. The root is 0, $p=1$
is initially a leaf, the shores are $2,3$ and $4,5$, and the old exterior
is $B=\{6,\ldots,59\}$. Plus is sign 0, minus sign 1.

Each of four groups will omit contacts with a different cross pair,
in order $(2,4),(2,5),(3,4),(3,5)$. For group $i=0,1,2,3$ use the
23 `neutral` rows followed by the two `link` rows indexed by the
**mates** of its omitted pair, in shore order. The latter table is
indexed by vertices 2 through 5. Denote the `shared` row by $R$.

The following facts are the finite premises. `verify_old()` checks them
directly, including the marking from common neighbours, independence
of every common neighbourhood and triangle-freeness of both signs.

* The old safe cap is 22. There are 214 safe 22-sets and 5,810 safe
  21-sets. Each ordinary row is ambient-independent and meets every
  safe 22-set. $R\cup\{1\}$ is ambient-independent and $R$ meets every
  safe 21-set. For each group the ordinary rows cover exactly $B$
  and the two mates. Each row, including $R$, is disjoint from some
  neutral row.
* On either old signed exterior the rank is 21. Every ordinary row
  hits every independent 20-set and $R$ hits every independent 19-set.
  Each shore union contains a whole old top. The paired transversals
  printed in [Checks.txt](Checks.txt) are disjoint, independent, off
  the indicated old row and each hits every old top.

To enumerate sets of prescribed size, branch on exclusion or inclusion
of a vertex. On inclusion forbid both remaining vertices of each incident
triangle from being taken together, and remove binary neighbours.
Each disjoint forbidden pair costs one available place. This is an
upper bound for pruning, so the recursion covers all admissible choices.
For signed-set checks start with just the side edges and no triples.

## 2. Full adjacency

Take $d=11$, $M=2^d-1$, $K=M+20$, $L=K-1$.
The groups $G_i$ have $L$ ordinary vertices each, indexed from zero
at $62+iL$, and one additional shared vertex $60+\lfloor i/2\rfloor$.
Thus 60 belongs to groups 0 and 1, and 61 to groups 2 and 3.

* Ordinary index $j$ uses row $\lfloor(j\bmod75)/3\rfloor$ of its
  group as its old neighbourhood and phase $j\bmod3$. Every row and
  phase combination occurs at least 27 times in each applicable group.
  The shared labels have phase zero and old neighbourhood $R\cup\{1\}$.
* Put 60 and 61 first, then the ordinary labels in group order. Between
  these new vertices put an edge exactly if they have no group in
  common, their old neighbourhoods are disjoint and the later phase is
  the earlier phase plus one modulo three. Each $G_i$ is independent.
  Any new vertex outside $G_i$ has more than 20 neighbours in $G_i$:
  take a disjoint neutral row and the required phase among the ordinary
  vertices there. The two shared vertices are nonadjacent.
* Add $D=4M+7$ disjoint edges, called padding pairs. Number their
  endpoints $62+4L+2j+b$ for pair $j$ and bit $b=0,1$. There are
  $M$ private pairs per group, then six pairs for $i<j$ in lexicographic
  order, then a reserve pair. On the pair for $i<j$ all ordinary
  vertices of group $i$ see endpoint 0 and all ordinary vertices of
  group $j$ see endpoint 1. The reserve pair is isolated from the rest.
* In group $i$ number the shared vertex by $t=0$ and the ordinary
  vertices by $t=1,\ldots,L$. The private pairs are indexed by nonzero
  $d$-bit vectors $x$ in increasing binary order. At each pair the
  vertex sees just the endpoint
  $$
           (t\bmod 2^d)\cdot x+\lfloor t/2^d\rfloor\pmod 2
  $$
  with the binary dot product. Each shared vertex uses this rule
  in both groups to which it belongs. There are no further edges.

All added edges are bare. Indeed there is no triangle with two old
vertices by row independence, nor with one by disjointness. Three
group vertices would require two successive phase increments to equal
one increment modulo three. Each padding endpoint sees an independent
subset of one group besides its mate, and the two ends have no common
neighbour. This also proves K₄-freeness and preserves every old marking
and the good signing. In particular the occurrences of 60,61 at $p$
are bare, even though each sees many vertices of $B$.

## 3. Cap and exact top description

A padding pair with both endpoints forbidden by a selection contributes
zero instead of at most one. Call it lost. Write $k_i$ for the number
selected in group $G_i$, including its shared label when present.

**Private pairs.** If $2\le k_i<M$ at least $k_i$ private pairs are lost.
If $k_i\ge M$ all $M$ are lost. Indeed the words in §2 are distinct
affine functions. Two distinct words differ at least $2^{d-1}-1$ times
on the nonzero inputs. For $k_i\ge 2^{d-1}$, agreement on two different
coordinates would prescribe two independent equations on the $d+1$
coefficients. Thus at most $2^{d-1}$ words agree on both. At equality
there can be at most three common coordinates (even the looser bound
of three suffices): the common coordinates must span dimension at most
two as augmented vectors $(x,1)$, and this span contains at most three
nonzero vectors. Above equality at most one coordinate can agree.
For $k_i\ge M$ even one is impossible because our list consists of
all linear functions followed by just 19 more words, and
$2^{d-1}+19<M$. A disagreement loses that pair.

**Small group counts.** Suppose all $k_i<M$. In any ambient-safe set,
subtract the lost pairs from the number of distinct selected group
vertices. Every group with at least two selected pays its full count
via private pairs, possibly counting a shared vertex twice. The unpaid
vertices can therefore only be ordinary singletons of groups with
$k_i=1$, and shared vertices with both their groups singleton. For $l$
ordinary singletons the six cross pairs pay at least $\binom l2$,
leaving at most one net ordinary vertex. With two unpaid shared vertices
there are no ordinary vertices selected. Thus the total net gain is at
most one without a shared vertex and at most two if one or both are
present. With no group vertices it is zero.

A selected ordinary vertex reduces the old safe allowance to 21, and
a selected shared vertex reduces it to 20, by §1 and bareness. Hence
the total is at most $C=22+D$. In a signed exterior, the corresponding
old allowances are 19 and 18. With any group vertex the exterior total
is therefore at most $20+D$.

**Large group count.** If $k_i\ge M$, at most 20 members of $G_i$
are missing. All other group vertices outside $G_i$ are excluded.
All its row types occur, forbidding $B$ and the two mates. The private
loss is $M$. At $k_i=K$ the shared vertex also excludes $p$.
Of the root and the two omitted link vertices at most two can be taken
because they form a triangle. At $k_i<K$ allow one more for $p$.
This gives at most $22+D$ in both cases. In the signed exterior only
the selected group and padding remain, giving at most $20+D$.

Consequently every exterior top at $b=21+D$ consists exactly of an
old signed top and one endpoint per padding pair. Conversely all these
choices work since there is no adjacency from the old vertices to the
padding. The root attains the full safe cap with any such top.
No independent outside transversal exists: take the old top within
the two anchor rows and on each padding pair choose an endpoint outside
the proposed independent transversal. The reserve pair is a bipartite
outside transversal in all four orientations.

## 4. Near witnesses and repairs

For each $i$ take all of $G_i$, no old vertices and no private pair
of that group. On every other pair choose one endpoint as follows.

* In the other group sharing its special vertex take bit 1 for every
  private pair. On the other two groups' private pairs take bit 0.
* For a cross pair involving $i$ take the endpoint opposite its ordinary
  contacts. Otherwise take bit 0. Use bit 0 for the reserve pair.

This gives $K+D-M=20+D=C-2$ independent vertices missing the two
specified link rows. Use this trace on the sign missing that link
edge. It contains exactly the stated shared vertex from $E$. The
blockers in the opening table are in $R$ and in the respective chosen
link rows. The program builds the full adjacency and checks each
trace and contact directly. No trace list is carried across signs.

For class 6 take the two reserve endpoints separately and $T=E$.
For the repeated-anchor class 7 take the same two colours. A near
missing both reserve endpoints can take one to form a top, so its old
part is an old top. This proves that each printed pair of packed rows
hits every member of the residual family. For example on plus repeating
2, use $\{10,11\}$ and $\{12,35\}$. This continues to work after
arbitrarily enlarging the outside support while retaining the reserve
edge, with every legal colouring, since every missed near still misses
the reserve. The verified blockers therefore coexist with successful
packing even though neither $p$-contact can be dropped from the original
middle row in the first assignment.

The finite run constructs all 24,716 vertices and 19,119,356 edges.
The full safe bound and top classification use the preceding argument,
not enumeration of all large traces. Replay commands are in the
[README](README.md).
