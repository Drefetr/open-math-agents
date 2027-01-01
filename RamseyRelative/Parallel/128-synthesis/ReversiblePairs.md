# Reversible pairs from one deletion per triangle

[SurvivorCube](SurvivorCube.md) forces a loss when a record is
activated. It need not restore that record when deactivated.
There is a different test in which **both alternatives are actual
selected pairs in the same triangle**, with their common endpoint
present in every pattern. The missing endpoint was physically
deleted, and the retained edge has a different surviving tip.

The main quantitative result is in §5. Grouping overlapping
triangles improves the loss coefficient by a factor of $3/2$.
It arose from a limitation of the reversible test. A different
deletion already pays at its uniform activity threshold (§4).

## 1. A finite selection lemma with incomplete responses

Let $H$ have safe rank at most $C$, where safety forbids triangles
and bare edges. Fix $r=C-k+1$ with $1\le k\le C$. Take $m$
vertex-disjoint triangles, numbering their corners $1,2,3$ locally.
For each word $z\in[3]^m$ delete the indicated corner in every
triangle, obtaining $H-Y_z$. Choose any intrinsic safe $r$-set
$Q_z$ there and any inclusion-maximal extension $S_z$ in $H$.
If some response does not exist we have a specific rank drop.

Call a coordinate active if $Q_z$ takes **both** surviving corners.
Assume at least $a$ coordinates are active in every word. For
integers $1\le l\le a$ and $1\le q\le l$, suppose
$$
      3^l\frac{\binom al}{\binom ml}
          > k\sum_{i=0}^{q-1}\binom li 3^i .                         \tag{1}
$$
Then some $q$ triangles have two specified distinct omitted-corner
options each. **Every** binary combination occurs on active
coordinates with a common deficit $d<k$ of the extensions. On these
triangles the $Q_z$ and $S_z$ have identical traces, since the
third point cannot return. All witnesses may be chosen from the
fixed response rule.

Indeed count pairs of words and $l$-sets of active coordinates.
Some $l$-set is active in at least
$3^m\binom al/\binom ml$ words. Restrict to one common deficit
losing a factor at most $k$, then project the words to these
coordinates losing a factor at most $3^{m-l}$. The resulting
ordinary ternary family has size greater than the sum in (1)
without $k$. It has no unspecified entries.

Here is the required counting bound. Call a set of coordinates
binary shattered if a choice of two symbols per coordinate gives
all products upon projection. In a family with no binary shattered
$q$-set, project away the last coordinate. Count each projected
word once and then charge its extra occurrences to pairs of last
symbols that extend it. There are three pairs. For each pair the
common projections cannot binary shatter $q-1$ coordinates, as
the last coordinate would extend them. Thus the upper bounds obey
the recursion with terms $B(l-1,q)+3B(l-1,q-1)$, starting with
$B(0,q)=1$ for $q>0$ and $B(l,0)=0$. This gives the stated sum.

In particular $a\ge(1/3+\epsilon)m$ and $\log k=o(m)$ suffice
for $q=\Omega_\epsilon(m)$ as $m$ grows. Take
$l=\lfloor\epsilon m/2\rfloor$. Each factor $3(a-i)/(m-i)$ for
$0\le i<l$ exceeds $1+\epsilon$. For $q=\lfloor c l\rfloor$
with $c>0$ sufficiently small, the sum is at most
$(3el/q)^q$ by the binomial volume bound, and (1) follows.
The one-third threshold is sharp for the incomplete word argument.
Declare active only the positions carrying a most frequent symbol
in each word, breaking ties consistently. No two positions can
then be binary shattered together on active coordinates.

## 2. Pricing the inactive triangles

Use a four-clique-free graph $G$ of maximum order at safe cap $C$.
Let $H=G-Z$ with $|Z|\le k-1$. Choose probability weights $w$
such that every intrinsic safe $r$-set in $H$ weighs at least $t$.
Put $\delta=2-3t$. For any such $Q$ take the two responses $F,S$
of [TrianglePayments §1](TrianglePayments.md). In brief, attach
$k$ independent sites all on row $Q$. This increases order, keeps
four-clique exclusion and creates no tip on an old bare edge.
An excess gives an $r$-set $F$ meeting $Q$ independently. Restart
with the same $H$ on row $F\cap Q$, now independent. The resulting
$S$ misses this row. Thus no point is used three times.

At a vertex $v$ let $c_v$ be two minus its multiplicity in
$Q,F,S$. These are nonnegative integers and
$\sum_v w_v c_v\le\delta$. For every triangle $K$ in $H$,
$$
                    \sum_{v\in K} c_v\ge 2-|Q\cap K|,               \tag{2}
$$
because the other two sets use at most four corners in total.
Thus for **any** packing of triangle masses $\lambda_K\ge0$
with incident sum at most $w_v$ at each $v$,
$$
                \sum_K \lambda_K(2-|Q\cap K|)\le\delta .           \tag{3}
$$
This charges partial losses as well as whole deleted triangles.
It also supplies a common exception set of weight at most $\delta$
outside which every triangle has exactly two corners in $Q$.
The exception can depend on $Q$.

If the $m$ disjoint triangles in §1 have all vertex weights at
least $\lambda>0$, set their masses to $\lambda$. For $Q=Q_z$
every inactive coordinate costs at least $\lambda$, even if one
corner survives in the selection. Hence we may use
$$
                      a=m-\lfloor\delta/\lambda\rfloor .             \tag{4}
$$
One may use heterogeneous masses by counting how many of the
cheapest have total weight at most $\delta$. If $Z$ is empty,
the two other responses may be exact maxima by using one site
per operation. Thus $2-t-2t_0$ may replace $\delta$, where
$t_0$ is the minimum weight of an exact maximum for the **same**
weights.

## 3. What is simultaneous, and the reduction

Write the two options on each chosen triangle as keeping $ux$
or $uy$. In a word keeping $ux$, the removed $y$ cannot support
that edge. There is a common neighbour in $H-Y_z$ outside the
triangle, necessarily absent from $Q_z$. It stays absent from
$S_z$. The tips for the two options of a single triangle must
differ, since a tip seeing all three corners gives a four-clique.
No tip on a retained pair can be another chosen triangle's
selected point or its deleted point. Thus these witnesses are
outside **all** the chosen triangles, though they may be shared.
In particular a triangle having only one edge with an alternative
tip cannot be chosen. Also no triangle on the chosen vertices
can draw one point from each of three different blocks, since
such points can all be selected. These assertions concern actual
simultaneous selections and their original edges.

At a least failure let $n=|G|>M(C)$, with $M$ triangle-free
Ramsey order. Suppose
$$
                    |Z|+m\le n-M(C-k)-1.                            \tag{5}
$$
Then every word must survive by smaller-cap comparison.
Conversely if (1), (4) and (5) hold but the reversible family
cannot exist, the proof yields either an order-improving row
operation or a word leaving rank at most $C-k$. The latter
already contradicts the smaller-cap theorem. When $|Z|+m<M(k)$
it gives the explicit cap-preserving gain from adjoining a
disjoint triangle-free extremizer at cap $k$. For example, if
fewer than $q$ of the packed triangles have two edges with
alternative tips, reversibility is impossible. In that particular
case one can also directly delete corners leaving unsupported
edges wherever possible.

## 4. Whole triangles dominate the uniform activity test

For $m$ disjoint triangles priced at $\lambda$ apiece, delete
$\lfloor m/3\rfloor$ **whole** triangles instead. Any surviving
$Q$ now pays twice per triangle by (3). Hence under (5)
$$
                  \delta\ge2\lambda\lfloor m/3\rfloor .             \tag{6}
$$
The same improvement to the exact-maximum price as in §2 applies.
In particular (4) gives at most $m/3+O(1)$ guaranteed active
coordinates. It cannot supply a linear reversible family by (1).
Even with unequal prices, deleting the most expensive third pays
at least the sum of the cheapest twice that many prices.
Reversibility remains available from **actual** activity, but the
uniform weighted estimate alone runs into the competing deletion.

## 5. A stronger deletion using overlaps

The competing deletion gives a general improvement even when
there is no prescribed disjoint packing. Keep the maximum-order
hypothesis of §2. Suppose every further deletion of $b$ vertices
from $H$ leaves intrinsic rank at least $r$, with $b\le |H|-r$.
Take the optimal minimax weights of
[TrianglePayments §2](TrianglePayments.md) at this depth in $H$,
with $t>1/2$. Put $h=2t-1$ and $N=|\operatorname{supp} w|$.
For every integer $L\ge1$ with $6L+1<b$ we obtain
$$
 \boxed{\displaystyle
 \delta\ \ge\
 \frac{2t(b-6L-1)}{3r(2+2/L)}
       \max\{h,2(h-\delta)\}.}                                      \tag{7}
$$
In particular if $b\to\infty$ and $b=o(r)$, then
$$
                 \delta\ge (4/27-o(1))b/r .                          \tag{8}
$$
This improves the previous coefficient $8/81$ by a factor of
$3/2$. No hypothesis on the heaviest vertices or on $b^2/(kr)$
is needed. At a least failure take $b=n-M(C-k)-1-|Z|$ whenever
it is in range.

Here are the inputs from the cited proof. The support points
all have marginal $t$ in an optimal law, so $N\le r/t$ and
there are no bare edges among them. Also $N>b$ since a surviving
selection cannot miss the entire support. There is a fractional
packing on triangles with vertex loads bounded by $w$ and mass
$\nu\ge\max\{h,2(h-\delta)\}/3$. We can require linearly
independent positive incidence columns, by moving along any
dependence until a column drops out. Column sums are all three,
so mass is preserved. In particular in **each** connected
component of this packing there are at most as many triangles
as vertices. Connectivity means linkage through shared vertices.

**Grouping lemma.** Partition the positive columns into groups
whose individual vertex unions have size at most $6L+1$ and
whose sum of union sizes is at most $(2+2/L)N$. This sum charges
repeated vertices anew across groups.

For a component with fewer than $L$ triangles keep the whole
component, at cost its own vertex count. In a larger component
take a spanning tree of its bipartite incidence graph rooted at
a vertex node. Work upwards, passing a remainder of fewer than
$L$ triangles at each node. At a triangle node combine that
triangle with the remainders at its at most two child vertices.
They form a connected family through the triangle. Output the
family if its size reaches $L$, otherwise pass it up. At a
vertex node concatenate nonempty child remainders, outputting
and clearing the accumulator whenever it reaches $L$. Each
child remainder contains the child triangle if nonempty, so
these families are connected through the vertex. Pass the
residue up. Output any final nonempty residue at the root.

Each group has at most $3L$ triangles and is connected, so a
group of $j$ triangles costs at most $2j+1$ vertices by adding
one overlapping triangle at a time. For a large component of
$e$ triangles there are at most $e/L+1\le2e/L$ groups. Its bill
is at most $(2+2/L)e$, proving the lemma by componentwise
independence of the columns.

**One physical deletion.** Sort groups by decreasing mass per
unit of billed cost. Take the longest prefix of summed cost at
most $b$. If any group is left out, this prefix costs more than
$b-6L-1$ and its average density is at least the overall average.
Thus in either case its mass is at least
$$
                  \frac{b-6L-1}{(2+2/L)N}\nu .
$$
Delete the union of these groups. It has size at most $b$,
even before crediting any extra overlap between groups. Every
surviving $Q$ misses every selected triangle. Applying (3) to
the selected columns charges twice their total mass in one
common comparison, proving (7). If the price fails, the same
order gain or rank drop as in §3 applies.

Take $L=\lfloor\sqrt b\rfloor$ for (8). It suffices to check
subsequences with $\delta=O(b/r)$, hence $t\to2/3$ and
$h\to1/3$. Substitution gives (8).

One further common deletion is available if $Z$ is empty.
For any $D$ of at most $k-1$ points take a surviving $Q$ after
deleting $D$ and the chosen groups, within the same budget $b$.
Run both row operations on $G-D$, using $k$ sites each. All
three selections avoid $D$ and are safe in $G$, so $D$ pays
$2w(D)$ in addition to twice the mass of any selected triangles
disjoint from $D$. In particular $w(D)\le\delta/2$ when
$|D|\le b$. This uses the original weights throughout.

The gain in (7) is a stronger obstruction to concentration.
It does not exclude less concentrated laws, nor convert arbitrary
reversible choices into a single order gain. The cap comparison
remains open. [Checks](reversible_pairs.py) test the grouping,
word projection, weighted loss and actual support switches.
This is a paper proof.
