# Pooling blockers across high-chromatic links

A group of openings can drop $m$ ranks even when **every
individual pair fails on actual maxima**. Both sides can
have arbitrarily high chromatic number. At fixed palette
size $r$ and large $m$, the worst-case number of target
pivots needed in the construction is exactly $m+r-1$.

Section 5 prices the net surplus of simultaneously usable
reductions via the local Shearer bound. A single Ramsey
price applies to their total rank. It does not require
the individual reductions to pay.

## 1. The physical construction

In a four-clique-free graph $G$ of safe cap $C$ remove
independent pivots $p_1,\ldots,p_m,q_1,\ldots,q_s$ (the
whole union independent) and a further set $Y$. Write $H$
for the induced remainder. Safety excludes triangles and
edges without tips. The surviving links are $A_i=N_H^*(p_i)$
and $B_j=N_H^*(q_j)$, where $N_H^*(v)=N_G(v)\cap V(H)$.

For a clean sufficient case assume the links are disjoint
and pairwise anticomplete in $H$, and the two unions have
distance at least three from each other. The latter extra
step is only across sides. Section 2 gives weaker checks.

For each source $i$ colour an induced subgraph on a set
$U_i\subseteq A_i$ meeting every original blocker, with
at most $r$ colours. The blockers are the originally bare
neighbour singletons and the edges of $G[A_i]$. For a
link of chromatic number $r+1$ one may omit one colour
class and include all isolates in the coloured part,
using $r\ge1$. No colouring is needed at the targets.

Choose an $m$ by $s$ array $f$ over $[r]$. Require
$$
 \left|\bigcup_{i\in D}\{j:f(i,j)=z_i\}\right|\ge |D|
 \quad(D\subseteq[m],\ z_i\in[r]).                              \tag{1}
$$
Join the class of colour $f(i,j)$ at source $i$ completely
to $B_j$ for each $i,j$.

**The output has safe cap at most $C-m$.** Indeed every new
triangle uses one source point and a target link edge.
That edge was already marked in $G$. No four-clique is
created since each target sees an independent set of
sources, and target links are triangle-free. No original
bare pair gains a tip. A selected source point of colour
$f(i,j)$ clears $q_j$ for return. It excludes all originally
bare neighbours there by bare contacts and forbids every
target edge by a triangle.

Any output-safe selection is originally safe. Let $D$
be its blocked sources and at each choose one selected
colour meeting an actual blocker. At least $|D|$ targets
can return by (1), along with all $m-|D|$ unblocked sources.
They return simultaneously by independence. This proves
the claim, with every selection using the same array.

Write $M(c)=R(3,c+1)-1$ and $L(C)$ for maximum order at
safe cap $C$. In a maximum-order graph at the least failing
cap, smaller-cap comparison gives
$$
           m+s+|Y|\ge L(C)-M(C-m).                              \tag{2}
$$
Here $m\le C$ by independence. No extremum on marks is used.

## 2. Overlap and partial eligibility

The proof works for arbitrary chosen independent subsets
$U_{ij}\subseteq A_i$ seeing all of $B_j$. Use the following
checks on the single proposed output.

* It is four-clique-free and keeps each surviving originally
  bare edge bare.
* For $x\in U_{ij}$, require $x\notin B_j$, all $xB_j$
  contacts present and those to originally bare neighbours
  of $q_j$ bare.

They suffice even with overlapping links. For each set of
blocked sources and one blocker per source take the union
of indices $j$ for which some chosen blocker at $i$ meets
$U_{ij}$. Its size must be at least the number of these
sources. A shortage of at most $h$ throughout still gives
$m-h$ returns. This includes masks of ineligible pairs.
One may restrict the tests to blockers that occur together
in the actual output, keeping the witnesses fixed.

In particular with a single source, assign each vertex of
a blocker cover to **one** target. Assume the source link
is at distance at least three from the union of target
links in $H$. On each edge between assigned vertices,
the two assigned links must have independent intersection
containing no originally bare neighbour of either target.
There is no condition between nonadjacent assignments.
Indeed a four-clique with two source points would require
an edge in such an intersection. A triangle with two
source points uses a formerly marked source edge, and
the intersection check protects the required bare contacts.
The other triangles are as in §1. This gives a one-rank
drop without separating the targets from one another.

## 3. The array cost

For any $m,r\ge1$ the choice $s=mr$ works by private
blocks of $r$ columns. A necessary condition for (1) is
$s\ge m+r-1$. In any $r-1$ columns every row misses some
colour, so all rows can be made to use only the remainder.
If $s<r$ a single row already fails.

For independent uniform entries a sufficient finite test is
$$
 \sum_{t=1}^m {m\choose t}{s\choose t-1}
 \left[\min\{1-r!/r^r,\ r(1-1/r)^{s-t+1}\}\right]^t <1          \tag{3}
$$
when $s\ge m+r-1$. A violation means $t$ rows all miss
a colour on the same $s-t+1$ columns. Each row contains
all colours with probability at least $r!/r^r$ just from
the first $r$ of those columns. The other estimate is a
union bound over the missing colour. Rows are independent.
This proves (3).

At fixed $r$ the minimum $s=m+r-1$ works for all large $m$.
For $r=1$ this is immediate. For $r>1$ write $u=s-t+1$.
When $u\ge K_r\log m$ the second probability bound is at
most $m^{-4}$ for a sufficiently large constant $K_r$.
The two binomials together are at most $(2m^2)^t$ for
large $m$, giving a vanishing sum. Otherwise $t=m-O_r(\log m)$,
the binomials are at most $\exp(O_r(\log^2 m))$ and the
first probability bound gives exponential decay in $m$.

## 4. Sharpness against arbitrary cross additions

The following is an order-below-extremality control.
For a triangle-free graph $F$ with an edge build a module
with one pivot, link $F$ and a spare universal tip on $F$.
The tips are nonadjacent. We need every edge of $F$ as a
possible exact maximum trace with neither tip selected.

Here are details of the [TraceJoins](TraceJoins.md) switch
construction for this use. Write $U$ for the link plus
the spare tip and $h=|E(F)|$. Use $l=|U|+2$ levels.
In each, index $h$ options by the edges. Take a full binary
tree with these leaves. Each internal node contributes a
fresh switch edge whose two ends see respectively the options
in its two child subtrees. Install no tree edges. For each
option $e$ run a length-three path with private interiors
to every point of $U-e$. All gadget edges are bare.

For a fixed safe base selection on the link and both tips,
the additional contribution is
$$
 lh(|U|-2)+l(h-1)+
 l\,{\bf1}\{\text{its trace on }U\text{ lies inside some }e\}.
$$
Indeed one interior point per path is available unless both
ends occur. A nonempty choice of $t$ options in a level
loses both ends at exactly $t-1$ switches (branch points
in the pruned binary tree), giving a bonus of one before
path losses. One fitting option suffices, and no options
attain baseline. With the bonus the base contributes at
most two, since the spare tip is excluded and choosing the
pivot prevents taking both link endpoints. Without it even
the full base cannot compensate. Each edge thus extends
to a maximum missing both tips. It stays safe on deleting
the pivot, since the spare tip still supports that edge.

Take disjoint modules, $m$ sources all with link $F$ of
chromatic number $r+1$, and $s$ targets each with link $K$
of chromatic number greater than $2^{m|V(F)|}$. Require
$r\ge2$, and both links to contain a pentagon and have
chromatic number above ten when testing every individual
pair. These exist by the shadow construction in
[ReturnJoins §6](ReturnJoins.md), starting from a pentagon.
The sum of the module caps is $C$.

Every individual pair fails to drop one rank by joining
its two links alone. On the pentagon on one side label
each opposite vertex by a consecutive pair with equal
contact bits and that bit. With more than ten colours
needed there are adjacent vertices sharing a label. Two
ones give a four-clique. Two zeros leave a contact-free
pair of edges. The corresponding exact maxima coexist
and survive. This argument uses the extra hypotheses for
the pair test.

Now open all pivots and permit **any** four-clique-free
additions between the union of source links and the union
of target links. In each target link some adjacent pair has
identical neighbourhood on the source links, by the bound
on $\chi(K)$. Its common neighbourhood $D_j$ there is
independent by four-clique exclusion.

If $s<m+r-1$, set aside $\min(s,r-1)$ targets. In each
source choose an edge missed by all the set-aside $D_j$.
Otherwise at most $r-1$ independent sets cover the edges
and the remaining vertices are independent, contradicting
$\chi(F)=r+1$. Take the exact maxima on these source edges
and on the chosen target pairs. At each target not set
aside discard just one of the two endpoints. Every crossing
contact still selected there has the discarded point as
a triangle tip. No selected crossing triangle remains,
since $D_j$ is independent. Other old conflicts were
already avoided. This loses at most $m-1$ points overall.
Thus even arbitrary such additions cannot drop $m$ ranks.
Together with §3 this proves the stated sharpness for
fixed $r$ and large $m$. The controls are not maximum-order
graphs. In one level the independent options hit every
maximum, so a new vertex on them increases order at the
same cap.

## 5. Weighting the actual recovery surplus

Stay in the same maximum-order graph at the least failure.
Pay a common deletion $Y_0$. Prepare any family of candidate
constructions as in §§1–2. Candidate $v$ removes its pivot
set $P_v$ and extra vertices $Y_v$ after $Y_0$, adds edges
$E_v$, and guarantees $d_v>0$ independent returns from
$P_v$. Require the following local proof of return, which
§1 supplies. Every originally safe selection on its remainder
obeying the specified bare exclusions and triangle tests
admits those returns in $G$. This proof must not rely on
any temporary loss of old triangle support.

Here is one explicit conflict graph $D$. Join two candidates if

* their pivots intersect or have an edge between them,
* their added edge sets have a common endpoint, or
* on the joint remainder the two restricted additions together
  create a four-clique.

One may use a supergraph, or restrict the candidate family.
The weighted estimate below requires a triangle-free conflict
graph. We make no assertion that arbitrary candidates have one.

**Compatibility proof.** For an independent family $I$ delete
the union of the paid sets and pivots, and install all its
surviving additions. A triangle can use additions from at most
one candidate since two edges of a triangle meet. Thus old bare
edges and all required bare contacts survive as bare, and the
required triangles survive whenever their vertices do.
A four-clique can use additions from at most two candidates
since their endpoints are disjoint. It was excluded locally
or by the pair check. Every output-safe selection therefore
admits the individual returns, which coexist since the pivot
sets are disjoint and anticomplete. In particular other
deletions can remove entire blocker tests without invalidating
a return. Put $d(I)=\sum_{v\in I}d_v$. Then $d(I)\le C$
by applying the argument to the empty selection.

Set $g(0)=0$ and $g(d)=L(C)-M(C-d)$ for $1\le d\le C$.
Smaller-cap comparison gives for every independent family
$$
 g(d(I))\le |Y_0|+\left|\bigcup_{v\in I}(P_v\cup Y_v)\right|.       \tag{4}
$$
For any real price $\lambda\ge0$ let
$$
 K_\lambda=\max_{0\le d\le C}\{\lambda d-g(d)\},\qquad
 w_v=(\lambda d_v-|P_v\cup Y_v|)_+ .
$$
Thus the selected weight prices rank at a common rate and
deducts the physical cost. The one correction $K_\lambda$
allows **arbitrary Ramsey jumps**. One may replace $g(d)$
for $d>0$ by the lower bound $M(C)+1-M(C-d)$ throughout.

Let $\rho_v$ be simultaneous independent-set marginal lower
bounds on $D$. For triangle-free $D$ one can use
$$
 \rho_v=\kappa\,\frac{\log(\deg_D(v)+2)}{\deg_D(v)+1}
$$
with an absolute $\kappa>0$ by Martinsson and Steiner,
[Local Shearer bound, Theorem 1.2](https://arxiv.org/pdf/2501.00567).
Mix their distribution equally with local minima of a random
ordering to cover bounded degrees. This is the only external
estimate here. For a fully explicit elementary alternative
use $1/(\deg_D(v)+1)$ alone, even for arbitrary $D$.

The resulting obstruction is
$$
 \boxed{\sum_v \rho_v w_v\le |Y_0|+K_\lambda.}                   \tag{5}
$$
Indeed drop nonpositive contributions from the sampled family.
The rest obey (4), hence their weight is at most the right
side even before crediting shared costs. Take expectations.
Conversely a strict violation selects an actual joint
smaller-cap reduction. No change of extremizer is needed.

One can keep the union saving. Thin the sampled independent
set to exact marginals $p_v\le\rho_v$ by independent retention
conditional on inclusion. For each physical point $x$ put
$z_x=\sum_{v:x\in P_v\cup Y_v}p_v$. Expected cost outside
$Y_0$ is at most $\sum_x\min(1,z_x)$. Thus
$$
 \lambda\sum_v p_v d_v-\sum_x\min(1,z_x)
                         \le |Y_0|+K_\lambda.                    \tag{6}
$$
In particular a vertex charged by many candidates is paid
at most once. A guarantee only on weighted independent-set
size suffices for (5). For (6) the simultaneous distribution
or its finite convex-duality equivalent is important.

For comparison, if $m$-rank candidates each cost $b$ and
$Y_0$ is empty, choose $\lambda=b/m+1$ in (5). This
bounds their total marginal mass by $K_\lambda/m$ even
when $g(m)\le b$. The selection can win entirely through
the cumulative rank drop. More generally $K_\lambda$ is
bounded independently of $C$ for any fixed $\lambda$:
disjoint union gives $g(d)\ge M(d)$, and $M(d)/d$ tends
to infinity by the elementary construction in
[ReturnSlots §2](ReturnSlots.md) and disjoint repetition.
Thus at bounded cost per returned point the total weighted
rank is bounded by a constant plus the shared bill.

[Checks](pooled_joins.py) exercise the array, the switch
construction, simultaneous returns and the shared-cost
inequality. These do not establish a supply of sufficiently
profitable compatible candidates in a first failure.
