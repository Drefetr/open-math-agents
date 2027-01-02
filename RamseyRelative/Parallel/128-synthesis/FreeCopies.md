# Putting the hub on one copy and a graph on the others

The need for a common partial order in [TraceWidth](TraceWidth.md)
can be a real obstruction even if **each individual trace** admits
an order. Yet on the very same opening an arbitrary triangle-free
graph can sometimes replace the order. In fact the construction
allows any four-clique-free graph with the right local safe ranks.

The gain is in physical order at unchanged cap. We do not claim
a profile improvement at equality.

## 1. One common construction

Safety forbids triangles and bare edges (edges without a common
neighbour). Write $s$ for maximum safe size. Open independent
centres $D$ of size $r$ and a hub $h$ anticomplete to them in
a four-clique-free graph $G$ of cap $C$. Also delete $Y$ disjoint
from them. Write $W$ for the remainder, $R_i=N(i)\cap W$,
$X=N(h)\cap W$. Use the induced exterior.

Keep a primary copy of each $i$ seeing $R_i$. Give its second
copy an exterior row $Q_i$. The second copies have no edges to
any copies. Require $G[Q_i]$ triangle-free. Put a four-clique-free
graph $J$ on the primaries, subject only to

$$
             ij\in E(J)\ \Longrightarrow\ R_i\cap R_j=\varnothing.
$$

No triangle mixes two primaries with the exterior. Thus the
result is four-clique-free and the supports of exterior edges
are independent of $J$. Use exactly those supports, including
both sets of copy tips, to test exterior safety.

For a row $A$ let it pass at $T$ if $T$ misses all isolates
of $G[A]$ and contains no edge of $G[A]$. Write $I(T),K(T)$
for indices passing respectively on $R_i,Q_i$. For any $P$
write $\rho_J(P)$ for the largest subset of $P$ safe **in all
of $J$**, retaining tips outside $P$. The exact output cap is

$$
    \max_{T\ \mathrm{exterior\ safe}}
       \bigl(|T|+|K(T)|+\rho_J(I(T))\bigr).                    \tag{1}
$$

Indeed all passing second copies are simultaneous. A primary
has exactly the row restrictions stated, and its remaining
conflicts are precisely those in $J$ with their original
supports. This proves attainment as well as the bound. With
triangle-free $J$, $\rho_J(P)=\alpha(J[P])$.

### When the second copy pays the hub

Here is a useful regime for applying (1). Require

* each edge inside any $Q_i$ already has a tip in $G$,
* on every exterior-safe $T$, passing $Q_i$ implies passing
  $R_i$ and being able to add $h$ to $T$ in $G$.

For example take $Q_i=R_i\cup X$ whenever there are no edges
between the two exclusive parts, and points in the intersection
are isolated in both rows. Then each union is triangle-free,
each row edge has its original tip, and all original bare pins
survive. Alternatively use $Q_i=R_i\cup U$ for an independent
vertex cover $U$ of the hub link containing all surviving bare
hub neighbours, with no edges from $U$ into $R_i$. This can
leave the other hub neighbours entirely unrestricted.

Exterior safety now implies original safety. All of $I(T)$
can return simultaneously, and if $K(T)$ is nonempty so can
$h$, since the opened vertices are independent. Thus for
$K(T)\ne\varnothing$ put
$$
 d(T)=C-|T|-|I(T)|-1\ge0,\qquad
 p(T)=1+d(T)+|I(T)-K(T)|.
$$
For empty $K(T)$ there is no test. Otherwise (1) is exactly
$$
                     \rho_J(I(T))\le p(T).                    \tag{2}
$$
This credits a failed second copy even when its primary can
still return. There is no requirement that two centres sharing
a hub contact be separated unless their primary rows intersect.

## 2. A simultaneous first-failure test

At order $L(C)$, the largest possible order at cap $C$, if
$r>|Y|+1$ every legal $J$ must fail (2), since the gain is
$r-1-|Y|$. In particular form one graph $E$ by taking the
union of cliques on $I(T)$ for all tests with $p(T)=1$.
These are actual original maxima with the hub and all
available centres. Every edge of $E$ must be **bare** in
a successful template, since a pair with a tip is safe.

Let $F$ join intersecting primary rows. If $E$ avoids $F$
and is triangle-free, install $J=E$. Hence in a maximum-order
graph there must then be a single test with $p(T)\ge2$
and $p(T)+1$ available centres independent in $E$. In
particular if every test has $|I(T)|\le p(T)+1$, and every
test at equality with $p(T)\ge2$ contains an edge of $E$
inside $I(T)$, the exact obstruction is an edge of $E\cap F$
or a triangle in $E$. This holds even allowing marked templates.

### Pay for just one extra vertex

Keep **all** second copies, but install primary copies only
on a set $P$ of $q=|Y|+2$ indices. The gain is one. Use the
same tests from the full construction. This time they are
sufficient with $I(T)$ on the left of (2) replaced by
$I(T)\cap P$, retaining the old $p(T)$ on the right.
Removing unused primary tips may shrink the exterior-safe
family. It cannot enlarge it. The passing rows do not
change for the remaining copies. Equivalently, extend the
template by isolated indices before removing their copies.

This gives a Ramsey price at **every common deletion**. Let
$P$ be any such set with pairwise disjoint primary rows.
Let $a$ be least with $q\le M(a)$, where $M(a)$ is the
maximum triangle-free order at independence at most $a$.
Use any $q$ vertices of such an extremizer as a template.
Maximum order forces a single test satisfying

$$
  d(T)+|I(T)-K(T)|\le a-2,\qquad
  |I(T)\cap P|\ge 2+d(T)+|I(T)-K(T)|.
$$

Indeed the induced template is triangle-free with independence
at most $a$ and must overdraw on some test. So even if $D$
is arbitrarily large the deficit is controlled by the inverse
Ramsey scale of the **deletion bill alone**. For $Y$ empty
this rules out even two disjoint rows. Moreover in that case
every pair must occur in $E$, since on a pair outside $E$ the
edgeless two-vertex template suffices regardless of overlap.

There is also a simultaneous covering constraint. For each
$j=2,\dots,a$ collect the **distinct** $j$-sets $A\subseteq P$
contained in $I(T)$ for some test with $p(T)=j-1$, and call
their number $n_j$. If $u_j$ counts independent $j$-sets of
the chosen template, then

$$
                  \sum_{j=2}^a n_j u_j/\binom qj\ge 1.
$$

Every permutation must place at least one collected set
on independent vertices, by failure of (2) on the restricted
primaries. Average the number of such events over the
permutations. This prices distinct demands, even when many
maxima witness the same demand. No selection is ever required
to survive from one permutation to the next.

## 3. Realizing the simultaneous obstruction

Fix **any** nonempty triangle-free demand graph $E$ on $r$
centres, with $m$ edges. Take $F$ to be its complement.
Build a triangle $h,a,c$. For each pair in $F$ add a point
$b$ adjacent to the pair and $h$, and give it one private
leaf. Do the same for each singleton centre. Call these
points $B$. Give each centre $i$ two private neighbours
$x_i,y_i$. For each edge $e=ij$ add a bundle of two options,
one seeing $x_i$ and one seeing $x_j$.

Use the bundles as leaves of a full binary tree. At each
internal node use two disjoint switch edges. For **each**
switch edge its ends see respectively all options below the
left and right child. Add nothing else. Every edge outside
the hub triangle is bare. Put
$$
             C=2r+2(m-1)+|B|+2.
$$

For any safe set containing exactly the centres $A$, its size
is at most
$$
                 C-|A|+\max_{e\in E}|A\cap e|.               \tag{3}
$$
Indeed the centres and private pairs start at $2r-|A|$,
the switches at $2(m-1)$, the pendant pairs at $|B|$, and
the triangle at two. If options occur in $j>0$ bundles,
exactly $j-1$ branching nodes have options in both children,
losing two switch points each. This cancels all options
outside any one active bundle $e$. Each chosen option there
indexed outside $A$ costs its own distinct private point.
This proves (3), including the case of no options.

For every $e=ij$ take $h,a$, the pendant leaves, centres
$i,j$, all private pairs elsewhere, both options of $e$,
and one compatible point per switch. This attains $C$.
Deleting $h,i,j$ from this selection gives a trace with
exactly $i,j$ available. Thus every edge really is demanded.

Use no deletion and $U=B\cup\{c\}$, ignoring $a$ in the
hub link. In both constructions the tested exterior sets
miss $U$, so the newly bare exterior edge $ac$ is harmless. For these tests $K=I$, and (3) on the original
return gives
$$
                d(T)\ge |I(T)|-\max_{e\in E}|I(T)\cap e|.
$$
If $I(T)$ contains an edge of $E$, its independence number
in $E$ is at most $|I(T)|-1$. Otherwise $d(T)\ge |I(T)|-1$.
Thus (2) always passes with $J=E$, gaining $r-1$.

For the opposite-side wiring of [TraceWidth §§1–3](TraceWidth.md),
every centre is an owner. Every edge of $E$ must be comparable
by the displayed maximum witnesses, and all other pairs are
forbidden comparisons by $F$. Conversely those comparisons
suffice by the same deficit bound, using width in place of
independence. Even separately, each trace passes by comparing
just one of its demanded pairs if present.

A common order exists precisely when $E$ is bipartite. Indeed
a directed two-step chain would require a triangle, so every
nonisolated vertex must be a source or a sink. Conversely
orient across a bipartition. Taking odd cycles of arbitrary
length at least five therefore separates the two constructions
on the **same** opening. The obstruction can require the whole
cycle of pair demands, since every proper edge subset admits
such an orientation.

The strict gain itself proves that these controls are below
maximum order at their cap. The remaining problem is
to find an affordable opening and compatible template at
maximum order. The [checks](free_copies.py) test (1) with
actual supports and the growing separation.
