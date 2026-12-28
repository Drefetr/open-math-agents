# Free rows on the direct seven sites

**Two deletions can be necessary.** [Two.md](Two.md) constructs
genuine signed K₄-free hosts of arbitrarily large safe cap. On both
shores of both signs the original outside bipartite hypothesis holds
and independent outside transversals are impossible. Every choice of
new rows retaining all but at most one label of the old anchor
union fails.
Deleting one contact from each anchor succeeds. Thus the one-deletion
question and the free-row question have different answers on these
hosts.

**Positive results.** Section 2 solves the two-row residual problem
exactly. Sections 3–4 give sufficient conditions for free repair
without any outside hypothesis. In particular one disjoint shore
suffices if both missing cross-pair unions hit every near set. The
near condition follows if the bare neighbour's signed exterior
row is empty. **Universal free repair under the four bipartite hypotheses
remains open.**

Base and reference both
[abf2f98c4966e44b27619648dad3607abbbc4330](https://github.com/Drefetr/open-math-agents/commit/abf2f98c4966e44b27619648dad3607abbbc4330).
The refreshed research branch had no intervening changes. Work is
isolated on `research/rr-05-free` under
`RamseyRelative/Parallel/05-free/`.

## 1. Setting and invariants

Use the [alternating root](../../Alternating/Split.md) of a signed
terminal set of order $N$ in a K₄-free host. Bare edges belong to
both sides, marked edges to their one assigned side, and every
surviving triangle uses both signs. The ambient cap $C\ge4$ bounds
sets containing neither a bare edge nor a triangle. Remove the root,
its bare neighbour $p$ and the four link vertices. Fix **one** sign
on the $N-6$ remaining labels $P$, giving a triangle-free $J$ with
$\alpha(J)\le b=C-1$. Tops, near sets and lower traces are independent
sets of sizes $b,b-1,m=b-2$ respectively, with empty lists allowed.

Write $A,A',D,D'$ for the old rows at $a,a',c,c'$, with $ac,a'c'$
missing and $ac',a'c$ retained. Each row hits every top and is
independent. Each shore's union hits every near set. These are the
original insertion tests with the root and one or both members of
a shore. Also $A\cap D'=A'\cap D=\varnothing$. The signed row $E$
of $p$ hits every near set missing $A\cup D$ or missing $A'\cup D'$.
Otherwise that set and $p$ and the corresponding two endpoints are
independent on the original side, hence safe, of size $b+2$.

An original outside transversal hits every top and avoids the chosen
shore's two rows. No argument here identifies the trace lists on
the two signs. We use the host only for properties of the original
data. The output is a triangle-free comparison graph of order $N+1$
at independence cap $C$ with $J$ induced.

Use sites $x,y,z,u,v,w,t$ with rows $X,Y,X',U,V,W,T$ in that order.
Their edges are
$$
 xy,\ yz,\ xv,\ zv,\ yt,\ uv,\ vw,\ wt,\ tu .
$$
The exact triangle conditions are independent rows with disjointness
on these edges. For each independent site set $S$ the exact cap test
is
$$
     |S|+\alpha\big(J[P-\bigcup_{s\in S}\mathrm{row}(s)]\big)\le C .
$$
The neighbourhood of any site is independent. In particular $y$
has three site neighbours and $v$ four, giving $|Y|\le m$ and
$|V|\le m-1$. The nonedge $yv$ forces $Y\cup V$ to hit every top.
It is bipartite, avoids $X\cup X'$ and has size at most $2m-1$.
These facts use no old row guarantees.

## 2. Exact residual theorem for the two moving rows

Fix $Y,V,U,W,T$ satisfying their own triangle conditions. Put
$K=U\cup W$ and $R=P-(Y\cup V)$. First require each of
$$
    K,\quad Y\cup U,\quad Y\cup W,\quad Y\cup V,\quad V\cup T
$$
to hit every top and $Y\cup K$ to hit every near set. These are all
tests omitting $x,z$. For each trace $I$ the remaining demands are
as follows. Missing any one means missing at least one.

| $I$ | Each of $X,X'$ must hit $I$ | $X\cup X'$ must hit $I$ |
|---|---|---|
| Top | If $I$ misses any one of $U,W,T$ | Always |
| Near | If $I$ misses $K$ | If $I$ misses any one of $U,W,T$ |
| Lower | Never | If $I$ misses $K$ |

In each column keep just the indicated demands $I\cap R$. Write
$\mathcal B$ for the first column and $\mathcal H$ for the second.
Empty demands fail. Otherwise it is necessary and sufficient to
use two independent subsets of $R$ meeting the indicated demands.
They may overlap.

**Proof.** The pairs with exactly one of $x,z$ have partner
$u,w,t$. The pair $xz$ has no other row to help it. The triples
are $xuw,zuw,yuw,xzu,xzw,xzt$. The sole independent four-set is
$xzuw$. There is no larger independent site set. A site set of
size $2,3,4$ must hit every trace of size $b,b-1,b-2$ respectively.
This proves the table, including the separate near test from $xzt$.
In the [anchored table](../../Private/Seven.md) the old anchor
assumptions discharge the extra tests.

### Deciding the demands and choosing a common part

Here are two equivalent finite tests. Neither adds an individual
top-transversal requirement.

1. Pick any bipartite support $M\subseteq R$ hitting $\mathcal H$.
   Duplicate every isolate of $J[M]$ in both rows. On each nontrivial
   component choose a proper two-colouring, with one flip bit.
   Every demand in $\mathcal B$ must see both colours or a duplicated
   isolate. Thus a demand seeing a single side per touched component
   and no isolate requires the corresponding flipped colours to be
   nonconstant. A solution exists exactly when some support passes
   these tests. Indeed a shared label can have no neighbour in the
   union, and adding an isolate to the other row only helps. All
   other labels give precisely a proper colouring. The common part
   can consequently be taken to be **all** the isolates. This is
   the [selector](../../Bipartite/Selector.md) applied to the new
   demand families.
2. List the maximal independent subsets $M$ of $J[R]$ hitting
   $\mathcal B$. For each such $M$, record the subfamily $F_M$ of
   $\mathcal H$ that $M$ misses. Success is equivalent to two
   records, possibly equal, with disjoint missed families. Indeed
   either row can be enlarged independently of the other, and an
   uncovered joint demand is exactly a common miss. In particular
   a single record with no misses can be repeated. With a prescribed
   independent common part $D_0\subseteq R$, discard demands it hits,
   remove $N_J[D_0]$ from the ground set and intersect all remaining
   demands with the new ground set. Apply the same test and restore
   $D_0$ in both rows. This is exact for requiring $D_0$ in both.

Before projection each trace needing both rows must contain at
least two support points in a solution. Delete any one point and
use the next rank's joint demand. This argument does not change the
colour requirement.

### A host filter on proposed obstructions

By [Selector §4](../../Bipartite/Selector.md), every lower trace in
an actual sign has a point complete to no top. Indeed if every point
had degree $b$, its neighbourhood would be a top, excluding that
point from each independent old link row. Each ambient neighbourhood
is safe, so such a point can see at most one link vertex in addition
to its $b$ neighbours. Adjoining all four link vertices to the lower
trace gives no bare edge and no triangle. Two links cannot use one
trace point, and a triangle with at least two trace points would be
monochromatic. This contradicts the cap. Completeness to a top is
equivalent here to degree $b$.

For instance, when all of a lower demand remains available, it can
share one independent row with **any one unprojected top** by choosing
such a point and then a nonneighbour in that top, allowing equality.
This argument need not survive projection or several simultaneous
demands. The abstract four-bag example of Selector §2 violates the
host filter and already admits the free repair in its §3.

## 3. A five-cycle with two old rows in different pairs

Set $X=A,\ U=A'$, placing the old rows at $x,u$ in different
pairs of twins. Build $H$ over $J$
by inserting $x,u$ with those rows and no edge between them.
Then $\alpha(H)\le b$ by the two old hitting tests. The remaining
sites form the induced five-cycle $yzvwt$. Their rows in $H$ are
$$
 \{x\}\cup Y,\qquad X',\qquad \{x,u\}\cup V,\qquad W,\qquad
 \{u\}\cup T .
$$
This gives exactly the required nine edges. After the triangle
conditions, the only tests left are that each of the five independent
pairs on the cycle cover every independent $b$-set of $H$. This
follows from $\alpha(C_5)=2$. In particular it does not ask $X'$
or $W$ to hit every top of $J$.

### A disjoint shore suffices when both missing pairs cover near sets

Assume $D\cap D'=\varnothing$ and both $A\cup D$ and $A'\cup D'$
hit every near set. This last condition holds if $E=\varnothing$.
We use no outside hypothesis or information about the other sign.

Set $Y=D',\ T=D,\ V=\varnothing$. Then $\{x\}\cup D'$ and
$\{u\}\cup D$ are disjoint independent transversals of the $b$-sets
of $H$. For example a $b$-set avoiding $x,D'$ would have to use
$u$ by the top property of $D'$. Its near part misses $A',D'$.
The other proof interchanges the indices. This pays four pairs of
the five-cycle. It remains to cover every $b$-set of $H$ by $X'\cup W$.

If possible take $q\in D'-A'$, interchanging both pairs of indices
first if necessary. Thus $q\notin A\cup A'$. Use
$$
                    X'=N_J(q),\qquad W=\{q\}.
$$
The rows are independent. $N_J(q)$ avoids $D'$ and $q$ avoids $D$.
Their union is $N_H[q]$, meeting every $b$-set by maximality.

Otherwise $D'\subseteq A'$ and $D\subseteq A$, so $A,A'$ each hit
every near set by the missing-pair assumptions. If $D'$ is nonempty
take any $q\in D'$ and use the same rows. No $b$-set of $H$ uses
exactly one new vertex, by the individual near tests. A $b$-set using
both and missing $N_J[q]$ would allow its lower exterior part to gain
$q$ while still avoiding $A$, impossible. Exterior tops are covered by
maximality. If $D'$ is empty but $D$ nonempty interchange the indices
in this nested case.

Finally, if both $D,D'$ are empty, $\alpha(J)\le b-2$ by their joint
near test. For nonempty $P$ one can use $X'=N_J(q),W=\{q\}$ for any
$q\in P$. Only $H$-sets using both new sites could have size $b$,
and their exterior parts are maximal. For empty $P$ use empty rows.
This proves the sufficient condition in all cases. In the main
blocked setting tops exist and all four old rows are nonempty.

### What remains with overlap and a nonempty bare-neighbour row

Here is a test for arbitrary $D,D',E$. Put $D_0=D\cap D'$ and
$$
                    Y=D',\qquad T=D-D_0,\qquad V=D_0.
$$
The overlap avoids $A,A'$ by the retained matching. The pairs
$yv,vt$ pass since any avoiding $b$-set of $H$ lies entirely in $P$
and misses $D'$ or $D$. Choose independent $X'\subseteq P-D'$
and $W\subseteq P-D$. The remaining three pairs impose the following tests on $b$-sets
$I$ of $H$.

* $X'\cup W$ hits every $I$,
* $W$ hits every $I$ missing $\{x\}\cup D'$,
* $X'$ hits every $I$ missing $\{u\}\cup(D-D_0)$.

For example if $q\in D_0$, take $W=N_J(q)$. This is off $D$ and
$N_H(q)=N_J(q)$. Every $I$ missed by $W$ contains $q$ and thus
meets $D'$. The exact remaining task is one independent row off $D'$
hitting the $I$ containing $q$ and those in the third requirement.
If $D_0=\{q\}$ and $A\cup D$ hits every near set, the third family
is contained in the first of these two lists, since $\{u\}\cup D$
hits every $I$. This is a private-trace test on an induced extension,
with no presumption that old rows can be trimmed for free.

## 4. A criterion allowing both old anchors to move

Let $B,D$ now denote **any** disjoint independent top transversals
of $J$, for example a retained matching pair. Choose three distinct
independent points $a,d,e$ outside $B\cup D$ such that $a$ has
no neighbour in $B$ and $d,e$ have none in $D$. With $N=N_J$ use

| $X$ | $Y$ | $X'$ | $U$ | $V$ | $W$ | $T$ |
|---|---|---|---|---|---|---|
| $\{a,d,e\}$ | $B$ | $N(a)\cup\{d,e\}$ | $N(d)\cup\{a,e\}$ | $\varnothing$ | $N(e)\cup\{a,d\}$ | $D$ |

Independence uses triangle-freeness and independence of the three
points. The hypotheses ensure disjointness along the nine edges.
Among $x,z,u,w$ any selection of $l\ge2$ sites covers at least
$l-1$ entire closed neighbourhoods of the three points. Indeed
each selected neighbourhood row has its centre in every other
row of this group. An avoiding exterior set can gain those points.
Every other independent pair includes $y$ or $t$, giving a top
transversal. For $xzt$ gain $a$ while missing $D$, and for $yuw$
gain $d$ while missing $B$. This proves the cap.

There is a short exact obstruction to this method. Put
$L=P-(N[B]\cup D)$ and $R=P-(N[D]\cup B)$. Trying both orders
fails exactly when for every $a\in L$ the set $R-N[a]$ is a clique,
and the reversed condition holds as well. Each clique has size at
most two. If $|R|\ge6$ and $|L|\ge3$, both sides must be independent
and disjoint, with missing cross edges forming a matching. Indeed
for adjacent $a,a'\in L$ the vertices of $R-\{a,a'\}$ seeing just
$a$ form an independent subset of the clique $R-N[a']$, hence
number at most one, and likewise for $a'$. No vertex sees both.
Those seeing neither form a clique of size at most two. If there
are two, neither one-sided class can be nonempty by the same
clique bounds. Thus $|R|\le5$, a contradiction. Now $L$ is
independent, so every point of $R$ misses at most one member of
$L$ apart from itself. A point in both sides would miss at least
two others. Adjacent points of $R$ would share a neighbour in $L$.
Hence $R$ is independent too, and the two clique tests give the
matching claim.

## 5. Residual question and finite checks

For a simultaneous failure each sign must fail §4 for **every**
ordered disjoint transversal pair. In §3 each assignment of the
shores must fail the sufficient tests. Most precisely, on each
sign and for **every** five-row choice passing the preliminary
tests of §2, the maximal-row list must be empty or every two
records, including a repeated record, must have a common missed
joint demand. This last condition is also sufficient for failure.
The four original bipartite supports need not solve any particular
projected demand problem. I have neither ruled out that simultaneous
obstruction nor realized it in a host. [Two.md](Two.md) shows why
a restriction to one released label cannot settle it.

All results above and the asymptotic construction are paper proofs.
[check.py](check.py) is an independent finite control using the
standard library. From the repository root run with Python 3.10+
and assertions enabled.

~~~sh
python3 -B RamseyRelative/Parallel/05-free/check.py
~~~

Actual output

~~~text
gadgets: 512 prefix subsets, 8 token subsets, 9 path contacts
residual: fixed=44127, assignments=2311519, feasible=6524
pivot: tuples=88534, ordinary=76852, nested=11682
three pivots: pairs=9860, constructions=60
~~~

The gadget controls enumerate subsets of the nine prefix positions,
subsets of the three cycle tokens and the three path pairs for each
type. They do not sample the probabilistic construction. Graph inputs
are all labelled triangle-free graphs on three through five points
at $b=\alpha(J)\ge3$. For §2 use orders three and four, all independent
fixed rows passing site-edge disjointness, imposing the $Y,V$ size
bounds only at order four. Compare each legal anchor assignment to
direct site occupation, then compare existence to both the support
flips and the maximal-row test.
For the one-pivot result in §3 use all three orders and every ordered old tuple satisfying
the row hypotheses, disjoint shore and missing-pair near tests.
Verify the produced rows, all site edges and the cap directly.
For §4 use all three orders and all ordered disjoint independent
top-transversal pairs. Try every allowed point $a$ and unordered
pair $d,e$. These inputs are abstract exteriors. The script does
not infer host realisability from them.
