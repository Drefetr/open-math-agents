# Four rows first on the direct nine edges

**The unrestricted implication is open.** The first four rows can always
be chosen. The obstruction must involve their completion. Here are new
restrictions on a putative failure on both signs.

* **Contact count.** In the case of no independent outside transversal
  anywhere, 18 ambient marked link-to-exterior incidences always allow
  free repair on **both** signs. At 19, each sign admits rows passing
  every test except possibly the lower rank, with at most one common
  contact left to test. Failure forces a lower set through that contact
  which also blocks $p$. In particular an empty signed row at $p$ on
  either sign suffices at 19. [Contacts](Contacts.md) gives the general
  construction, the finite part and the additional necessary cycles.
* **Geometry.** For every ordered disjoint pair $B,D$ of independent
  top transversals, every point outside $B\cup D$ has distance at most
  two from $B$ or is adjacent to $D$. In particular a failure has at
  most two components on each sign. Section 4 restricts even the
  two-component case. These implications need no contact count.
* **Scope of local choices.** [Example](Example.md) gives a genuine
  signed host satisfying all four outside hypotheses with independent
  blockage everywhere. Neither sign allows seven rows chosen from the
  empty row and **all** local covers defined in Contacts, even with
  repetitions. Both signs admit explicit free rows. The same example
  shows why the printed three-pivot construction in 05 needs a correction.

These statements concern a fixed terminal signing. We make no assertion
about all signings or all live routes, impose no budget at either anchor,
and use no criticality, leaf assumption or saturation.

## 1. The first four rows

Use the setting of [Split](../../Alternating/Split.md) and
[Seven §1](../../Private/Seven.md). On the $N$ terminal labels of a
finite $K_4$-free ambient graph of safe cap $C\ge4$, retain ambient
bare edges on both sides and split every terminal triangle by signing
its marked edges. Safe means avoiding both bare edges and triangles.
Remove the root $r$, its only bare neighbour $p$ and the four marked
neighbours inducing the alternating square. On one side let $J$ be the
induced graph on the remaining labels $P$. It is triangle-free.
An independent set in the original side is safe, and adjoining $r$
to an exterior independent set is safe. Thus $\alpha(J)\le b=C-1$.
Use **all** independent sets of sizes $b,b-1,m=b-2$ as tops, nears
and lower traces. The two sides use separate trace lists throughout.

Write $A,A'$ and $D,D'$ for the original rows of the two shores,
with $AD',A'D$ denoting the retained matching. Each is independent
and hits all tops. The union on each shore hits all nears. For a missed
trace adjoin $r$ and the missed link vertex or shore safely. A triangle
using a single new link and two trace points would need a retained
contact, by splitting. Retained pairs have disjoint rows.

For rows $X,Y,X',U,V,W,T$ in site order $x,y,z,u,v,w,t$ require
independence in $J$ and disjointness at
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. These are exactly the triangle tests.
For independent sites $S$ the maximum independent size with that site
part is
$$
 |S|+\alpha\left(J\left[P-\bigcup_{s\in S}R_s\right]\right).
$$
It must be at most $C$. This argument only uses the output graph.
A successful output keeps $J$ induced and has $|P|+7=N+1$ vertices.

**Four-row equivalence.** Pick arbitrary independent $X,X',U,W$,
allowing repeats. For a trace of size $b-i$, $i=0,1,2$, at least
$3-i$ of these four indexed rows must meet it. Indeed all missed
sites can be used together and there is room for $1+i$. Conversely
this excludes every violation using those sites alone, since smaller
exterior sets leave room for all four.

**A guaranteed tuple.** Let $q\in P-(A\cup A')$. Use
$$
        X=A,\quad X'=N_J(q),\quad U=A',\quad W=\{q\}.
$$
An independent set avoiding $N_J[q]$ can gain $q$ without hitting
either old row. This pays the pair $zw$, either triple containing
it, and the four-set by the original rank bound, top tests and joint
near test respectively. All other pairs and triples pass by those
same original row tests. In the stipulated blocked case a top exists
(otherwise the empty row suffices outside), and an outside bipartite
transversal supplies such a $q$. This already rules out every
construction aimed only at the four-row conditions. It does not
require the four old link rows to work together.

## 2. Completing a tuple and reversing the elimination

Put $L=X\cup X'$, $K=U\cup W$. List independent $Y\subseteq P-L$
and $T\subseteq P-K$ with $Y\cap T=\varnothing$. For each choice
perform exactly these tests.

| Sites | Requirement |
| --- | --- |
| $yu,yw$ | Each of $U,W$ hits every top missing $Y$ |
| $xt,zt$ | Each of $X,X'$ hits every top missing $T$ |
| $yuw,xzt$ | $Y\cup K$ and $T\cup L$ each hit every near |
| $yv,vt$ | An independent $V\subseteq P-(L\cup K)$ hits every top missing $Y$ **or** missing $T$ |

The last row is a single transversal problem, with $V$ allowed to
overlap either $Y$ or $T$. These tests are exhaustive. Of the 27
independent masks, 16 use only $xzuw$. Three more are the remaining
singletons. The table accounts for the other eight. Thus failure
means **every** passing tuple and preliminary choice produces an
infeasible last list, including the case of no preliminary choice.
One may test only maximal independent sets for $V$ on its domain.

For comparison fix $Y,V,U,W,T$ first, with their triangle tests.
The initial top lists are $K,Y\cup U,Y\cup W,Y\cup V,V\cup T$,
and the initial near list is $Y\cup K$. The two remaining independent
rows live off $Y\cup V$ and may overlap.

| Trace | Each row must hit | Union must hit |
| --- | --- | --- |
| Top | If it misses any of $U,W,T$ | Always |
| Near | If it misses $K$ | If it misses any of $U,W,T$ |
| Lower | Never | If it misses $K$ |

This follows by separating masks with one and two of $x,z$.
Among maximal rows meeting the individual list, record the union
demands missed by each. Two such records, allowing repetition,
must have disjoint missed lists. Enlarging either row within the
domain proves equivalence, as in 05 §2. A genuine obstruction needs
failure of these tests on both signs of the same host. No hitting
test is inherited by an edited row.

[check.py](check.py) generates the 27 masks from the nine edges,
checks all 128 possible membership patterns for a single label
and compares both eliminations to direct occupation on all
$3\cdot 2^7$ trace hit patterns. This checks the logical decompositions
even for hit patterns that cannot be realized.

## 3. Checking 05 §4 on every ordered pair

In §§3–4 let $B,D$ denote **any** ordered disjoint independent top
transversals on one sign. Use $N=N_J$. For the printed 05 test take
three distinct independent points $a,d,e$ outside $B\cup D$, with
$a$ anticomplete to $B$ and $d,e$ anticomplete to $D$.

**Correction.** The printed row $N(a)\cup\{d,e\}$ can contain an edge.
The problem occurs exactly when $a$ has a common neighbour with $d$
or $e$, and likewise for the other neighbourhood rows. Even the
abstract existence implication under just those pivot and transversal
hypotheses fails. In $K_{5,4}$ the larger part is the unique top at
$b=5$. Use two singleton transversals there and its three remaining
points as pivots. The smaller part is a near. At least three indexed
rows must meet the top and two the near, yet no independent row meets
both. This graph violates the original joint near condition and cannot
stand for a real host. [Example](Example.md) exhibits the row error
itself on a real host. The clique consequence in 05 §4 cannot be inferred
from failure of the printed construction.

Here is a replacement test that also treats shared neighbours. Put
$S=\{a,d,e\}$ and
$$
 R_i=N(i)\cup\{j\in S-\{i\}:N(i)\cap N(j)=\varnothing\}.
$$
Use $(X,Y,X',U,V,W,T)=(S,B,R_a,R_d,\varnothing,R_e,D)$.
All rows now satisfy the triangle tests. This assignment works if
and only if both conditions hold.

1. No top misses two of $R_a,R_d,R_e$.
2. No **maximal** near misses $B\cup R_d\cup R_e$ or
   $R_a\cup R_d\cup R_e$. Maximal here means under inclusion in $J$.

Indeed every pair containing $y$ or $t$ passes, and $S\cup R_i$
contains $N[i]$. An avoiding set can gain $i$. Internal triples
using $S$ gain two points, the four-set gains three, and $xzt$
gains $a$ off $D$. This leaves just the listed pairs and two near
tests. A top missing two rows contains both corresponding pivots
by maximality, so they share a neighbour. A near missing
$B\cup R_d\cup R_e$ contains $d,e$, since adding either if absent
would give a top off $B$. Any extension to a top must use a point
of $B$, which is neither a pivot nor adjacent to $d,e$. It would
still miss both rows. For a near missing all three $R_i$, at most
one pivot can be absent by the rank bound. If exactly one is absent,
the two present pivots have common neighbours with each other and
with the absent one, by the definition of $R_i$. Adding the absent
one therefore gives a top missing all three rows. If all three
are present, any extension also misses all three. This proves
the equivalence after test 1. In particular pairwise distances
at least three suffice. Failure requires one of these explicit
witnesses for **every** admissible ordered choice.

## 4. A distance test and disconnected exteriors

**One point far from one row suffices.** Assume tops exist.
Take $f\notin B\cup D$ with no neighbour in $D$ and distance
at least three from $B$ (infinite is allowed). Choose any $q\in B$.
Use the following rows.

| $X$ | $Y$ | $X'$ | $U$ | $V$ | $W$ | $T$ |
| --- | --- | --- | --- | --- | --- | --- |
| $D\cup\{f\}$ | $B$ | $N(f)$ | $B\cup N(f)$ | $\varnothing$ | $\{f\}\cup(N(q)-D)$ | $D$ |

The distance assumption makes $U,W$ independent and the stated
avoidances give every edge disjointness. All pairs pass by $B,D$
or $N[f]$. Every triple covers $N[f]$ and at least one of $B,D$,
so a missed near gains $f$ off a transversal. The four-set covers
$B,D,N[f],N[q]$, including the contacts deleted from $W$. A missed
lower trace gains $f,q$ off $D$, impossible. Thus in a failure
$$
     P\subseteq N^{\le2}[B]\cup N[D]
$$
for every ordered pair, with $N^{\le2}$ denoting the closed distance-two
neighbourhood. The test does not require three pivots.

**Components.** Tops are products of component maxima. Say a row
supports a component if its restriction meets all maxima there.
Every top transversal supports some component, since otherwise the
misses combine. It may be restricted to any one it supports. Two
disjoint independent top transversals exist by the retained matching.
If they can be localized with a component unused, any point in that
component works as $f$. Hence a failure has at most two components.
With two components neither admits two disjoint independent transversals
of its maxima. Every old link row supports exactly one component,
opposite to the one supported by its retained partner.

Suppose there are two components $K_1,K_2$ of ranks $k_1,k_2$.
In each choose one independent transversal of its maxima, $B,D$
respectively. If $K_1-B$ has a bipartite transversal $Q=Q_1\cup Q_2$
of the maxima of $K_1$, take its independent parts and use
$$
 (X,Y,X',U,V,W,T)=
 (D\cup Q_1,B,D\cup Q_2,N(q),\varnothing,\{q\},D)
$$
with $q\in K_1-B$. Choose $q$ outside $Q$ if possible, and otherwise
adjacent to $B$ by connectivity. The rows satisfy the triangle tests.
The pairs pass by $B,D,N[q]$. Triples containing $x,z$ cover $D,Q$,
losing one in each component. The others cover $N[q]$ and $D$ or $B$,
so gain $q$ off a transversal. For the lower test we need loss two in
$K_1$ in addition to the loss in $K_2$. If $q\notin Q$ gain $q$ while
missing $Q$. Otherwise $Q=K_1-B$ and the remainder lies in $B$
minus at least one neighbour of $q$. We have $|B|\le k_1-1$ since
$Q$ hits all local maxima and misses $B$. This proves the claim.

Under the outside bipartite hypotheses, a shore whose two rows support
different components now suffices. Localize its outside transversal to
one component, use the corresponding supported row there as $B$, and
use its retained partner on the other component. Thus in a two-component
failure the two rows of each shore support the **same** component,
the two shores support opposite components, and each shore's outside
transversal can only support the other component.

There is one further restriction. Denote the two localized pairs by
$A,A'$ in $K_1$ and $D,D'$ in $K_2$. Suppose each pair covers all
local sets one below its component maximum. After interchanging
components if necessary, $K_1$ has at least two vertices since $b\ge3$.
As we have already excluded disjoint local transversals, $A,A'$
intersect. Their union cannot cover this connected component, since
a point in the intersection would then be isolated. Choose
$q\in K_1-(A\cup A')$ and use
$$
 (D',A,\{q\},A',\varnothing,N(q),D).
$$
Every pair passes by an individual transversal or $N[q]$. For
$xzt,yuw$ use the assumed local near coverage. For $xzu,xuw$ use
$D',A'$ on different components. For $xzw,zuw$ gain $q$ off $D'$
or $A'$. For the four-set gain $q$ while still missing both.
Thus some shore must miss a local near. Its **unrestricted original
shore union** then hits every maximum on the other component, or the
two misses would combine to a missed original near.

## 5. Provenance and replay

The refreshed source `research/rr-12-synthesis` was
[`c2abbfcc9dec9371162213c0e5f47e5d15284953`](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953),
identical to the reference (zero commits and zero files changed).
Git HTTPS certificate verification failed. The GitHub connector supplied
the isolated source snapshot and separate reading copies at the pinned
commits. Their Git blob hashes matched [Sources.json](../12-synthesis/Sources.json).
The destination branch `research/rr-14-fourrows` was absent at the
initial check. Only `RamseyRelative/Parallel/14-fourrows/` is changed.

* [05](https://github.com/Drefetr/open-math-agents/tree/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free)
  gives the forward test, the pivot claim checked here, and the
  union-budget example.
* [03](https://github.com/Drefetr/open-math-agents/tree/69264e76f81e0ce51ddb8a8604ac2be58bed93cb/RamseyRelative/Parallel/03-frontier)
  and [Hybrid](../12-synthesis/Hybrid.md) force a projected lower
  obstruction using anchor retention. The tests here allow all labels
  to move, so that forcing premise is unavailable.
* [09](https://github.com/Drefetr/open-math-agents/tree/7bca6a1eb35ead938605ba9eef7597aac4001dd2/RamseyRelative/Parallel/09-search)
  gives the direct masks, contact bound and compact base used below.

Run from the repository root with standard-library Python 3.10+ and
assertions enabled. [Checks.txt](Checks.txt) records actual output.
The optional JSON export writes the complete generated host in 09's
format. No pinned checkout or solver is needed for the replay.

~~~sh
set -eu
out=$(mktemp -d)
cd RamseyRelative/Parallel/14-fourrows
for f in check contacts example; do
    python3 -B "$f.py"
done > "$out/checks"
diff -u Checks.txt "$out/checks"
python3 -B example.py --json > "$out/wheels.json"
~~~

Sections 1–4 are paper proofs. Besides the mask equivalences the
finite controls enumerate ordered disjoint pairs on labelled
triangle-free graphs of orders three through five at $b=\alpha\ge3$,
and check the distance construction and the 60 original pivot choices
there. These orders do not detect the shared-neighbour error.
The contact classifications use exhaustive finite checks and the
wheel example uses a finite base check. Their precise scopes are in
the linked proofs. There is no Lean formalisation here, no new axiom
and no change to any numerical endpoint or certificate. It remains
to force a completion for some tuple on one sign, or realize simultaneous
failure of the full §2 test.
