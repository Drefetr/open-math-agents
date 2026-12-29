# Erdős 151 · Free rows and the limits of a neighbourhood pivot

**All full neighbourhood pivots can fail together.** [Host.md](Host.md)
gives genuine hosts of arbitrarily large cap. For one signing both
shores are disjoint on both signs, $E=\{e\}$ is a single bare contact,
both deficit lists are nonempty, and all four outside regions have
bipartite top transversals but none has an independent one. With the
five rows in §1 fixed, no successful $X',W$ even **contain the full
closed neighbourhood of any exterior point in their union**. This holds
for all eight orders on the same host. Yet on every order those same
five rows work after dropping part of a neighbourhood.

**Positive theorem.** On one sign with $D\cap D'=\varnothing$, suppose
both lists are nonempty with a common point $e$, as happens for a
singleton $E$. Free direct repair succeeds if $e$ has no neighbour in
at least one of the four link rows, or if its degree in $J$ is at
most two. Sections 3–4 give more general versions. No outside
transversals, saturation, criticality or leaf are needed. The
universal free-row implication remains open.

## 1. Three exact conditions from the five-cycle

Use the [alternating boundary](../../Alternating/Split.md) in a terminal
set of order $N$ with root $r$, bare neighbour $p$ and marked four-cycle
on shores $a,a'$ and $c,c'$. The finite K₄-free ambient host has safe
cap $C=b+1\ge4$, where a safe set has no ambient bare edge or triangle.
The two sides keep every ambient bare edge and partition marked ones
by a single signing splitting every surviving triangle. On one side
let $J$ be induced on the remaining $P$ of size $N-6$. Write
$A,A',D,D',E$ for the exterior rows of $a,a',c,c',p$, with
$ac',a'c$ retained and $ac,a'c'$ missing. Write $N(q)=N_J(q)$,
$N(S)=\bigcup_{q\in S}N(q)$ and $N[q]=N(q)\cup\{q\}$.

Independent sets in the original side are safe. Inserting $r$ gives
$\alpha(J)\le b$. Tops, nears and lower traces are **all** independent
sets of sizes $b,b-1,b-2$ in this $J$. Each link row is independent
and hits the tops, and each shore union hits the nears, by the safe
insertions of $r$ with one or both shore members in Split. The retained
matching gives $A\cap D'=A'\cap D=\varnothing$. Define
$$
 F_0=\{I\text{ near}:I\cap(A\cup D)=\varnothing\},\qquad
 F_1=\{I\text{ near}:I\cap(A'\cup D')=\varnothing\}.
$$
Each member meets $E$ since otherwise it could take $p$ and the two
missing-pair endpoints on the old side. Here $p$ misses all four links
by bareness of $rp$. If both lists are nonempty and $E=\{e\}$, then
$e$ belongs to every member of both and lies outside all four rows.

Use sites $x,y,z,u,v,w,t$ with rows $X,Y,X',U,V,W,T$ and edges
$xy,yz,xv,zv,yt,uv,vw,wt,tu$. Independent rows disjoint along edges
give exactly the triangle conditions. For every independent site set
$S$ the remaining test is
$$
 |S|+\alpha(J[P-\bigcup_{s\in S}\mathrm{row}(s)])\le b+1.
$$
This follows by maximizing its exterior completion. After rewiring
we check ordinary independence in the output graph with $J$ induced.

Assume $D\cap D'=\varnothing$. Start as in
[05 §3](https://github.com/Drefetr/open-math-agents/blob/d94f64daa44176a1e20a841d37a1109aca40dbdd/RamseyRelative/Parallel/05-free/README.md).
Insert nonadjacent $x,u$ over $J$ with $X=A,U=A'$ to obtain $K$.
Using neither, one or both adds $0,1,2$ to respective exterior bounds
$b,b-1,b-2$. Thus $\alpha(K)\le b$. Use $Y=D',T=D,V=\varnothing$.
On the cycle $y,z,v,w,t$ the five rows **in $K$** are
$$
 \{x\}\cup D',\quad X',\quad\{x,u\},\quad W,\quad\{u\}\cup D .
$$
Require independent $X'\subseteq P-D'$ and $W\subseteq P-D$. These
are all remaining triangle conditions. Since the cycle has independence
two, each independent pair must hit every independent $b$-set of $K$
by its row union. This is sufficient too, including when the list is empty.

| Pair | Exact test |
|---|---|
| $yv$ | Automatic. A miss is a top avoiding $D'$. |
| $vt$ | Automatic by $D$. |
| $yw$ | $W$ hits $F_1$. A miss must omit $x$ and use $u$. |
| $zt$ | $X'$ hits $F_0$. A miss must omit $u$ and use $x$. |
| $zw$ | $X'\cup W$ hits every independent $b$-set of $K$. |

For the individual tests the converse follows by appending $u$ or $x$
to a missed near. Neither $X'$ nor $W$ has to hit all tops alone.
All successes give $|P|+7=N+1$ at cap $C$.

## 2. Exact decoupling and partial neighbourhoods

Take $q\notin A\cup A'\cup D$ with $N(q)\cap D'=\varnothing$.
Every $q\in D'-A'$ works as a candidate. Under the prescriptions
$q\in W$ and $N(q)\subseteq X'$ the following two independent-set
problems are necessary and sufficient, with no coupling between them.

* Choose $R\subseteq P-(D\cup N(q))$ independent hitting $F_1$.
* Choose $S\subseteq P-(D'\cup N(N(q)))$ independent hitting the
  members of $F_0$ containing $q$.

Indeed $N_K[q]=N[q]$ hits all independent $b$-sets of $K$ by maximality.
Moreover, any $I\in F_0$ missing $N(q)$ must contain $q$, since
otherwise it could gain $q$ to make a top missing $D$. Conversely
one containing $q$ misses $N(q)$. Thus take
$$
                         W=R\cup\{q\},\qquad X'=S\cup N(q).
$$
The domains give independence after extension, using triangle-freeness
for $N(q)$, and the required edge disjointness. The sites $z,w$ are
nonadjacent. Necessity follows by using the final rows themselves as
$R,S$. The double neighbourhood is the union of open neighbourhoods,
which can include $q$.

**Nested case.** If neither order gives a candidate in $D'-A'$,
then $D'\subseteq A'$ and $D\subseteq A$. The same tests are exact
for **any** $q\in D'$ even though $u$ now sees $q$. The only change
is $zw$. A $b$-set missing $N[q]$ must use $u$. If it omits $x$
its near part belongs to $F_1$, hence meets $W$. Otherwise its lower
part $M$ avoids $A,A'$ and $M\cup\{q\}$ is in $F_0$ because
$D\subseteq A$ and $q\notin A\cup D$. Thus $X'$ hits $M$ since
it cannot use $q$. The argument needs no condition on $E$. If only
$D$ is nonempty reverse the indices. When both are empty
$\alpha(J)\le b-2$, so only sets using both $x,u$ can reach $b$.
Their exterior parts are maximal in $J$, hence $X'=N(q),W=\{q\}$
work for any point $q$, or use empty rows on empty $P$.

**Distance test.** For a common $e$ outside all four rows and a
candidate $q\ne e$ as above, $e$ pays both tests at distance at least
three (including infinite distance). At distance one the second list
is empty and only the first test remains. At distance two the first
passes and only the second remains. For $q=e$ use the tests directly.
In the absence of a common point the two tests still apply verbatim.
If both lists are empty this recovers 05, including the nested case.

**Exact modification.** For a neutral $q$ keep $q\in W$ and put any
$L\subseteq N(q)-D'$ into $X'$. Choose $W$ independent off $D$
hitting $F_1$. Now $X'=L\cup S$ works exactly when $S$ is independent
off $D'\cup N(L)$ and hits both the $F_0$ members missed by $L$
and the exterior parts of all independent $b$-sets of $K$ missed
by $W\cup L$. This is §1 with the remaining demands restored.
Every exterior part under test has at least $b-2$ points, so one may
discard every neighbour in no lower trace. If $L$ keeps all other
neighbours the decoupling still works, with $N(L)$ in the second
domain and $N(q)$ still excluded from the first.
[Host §7](Host.md#7-all-centres-fail-and-the-direct-graph-succeeds)
uses precisely this escape. A whole closed neighbourhood cannot be
split more flexibly between the two independent rows. Whichever
contains the centre forces all its neighbours into the other.

## 3. A direct theorem with an independent transversal of one deficit list

Keep $D\cap D'=\varnothing$. Take $(Y,U)$ to be $(D',A')$ in either
order. Suppose an independent $R\subseteq P-(D\cup Y)$ is anticomplete
to $Y$, hits $F_1$, and contains a point $q$ outside $U$.
In particular if $F_1$ is nonempty the last condition is automatic.
Use these direct rows.
$$
 \begin{array}{c|ccccccc}
 &X&Y&X'&U&V&W&T\\ \hline
 &N(q)&Y&(D-N(q))\cup\{q\}&U&\varnothing&Y\cup R&D
 \end{array}
$$
Both $Y,U$ are top transversals disjoint from $D$.
The rows are independent, using triangle-freeness at $q$, and adjacent
rows are disjoint. In particular $X$ misses $Y$, and $X'$ misses $Y$
because $q\in R$. Check all site tests from scratch.

* Every independent pair uses a top transversal or is $xz$,
  which covers $N[q]$ and so hits every top by maximality.
* The triples $xzu,xzt,xzw,xuw$ cover $N[q]$ and respectively
  $U,D,Y,Y$. A missed near could gain $q$ while avoiding that
  top transversal. Both $yuw,zuw$ cover $A'\cup D'\cup R$,
  hence hit every near by the definition of $F_1$.
* The only four-set $xzuw$ covers $N[q]$ and $D\cup D'$.
  A missed lower trace could gain $q$ while still missing the
  shore union. There is no larger independent site set.

Thus only **one** deficit list needs an independent transversal
compatible with this choice of $Y,D$. In particular try $R=E-(D\cup Y)$
when it has the required hits and compatibility. If a common $e$ is
in every near of both nonempty lists, take $R=\{e\}$ and choose
as $Y$ any row with no neighbour of $e$, reversing both indices
first if needed. This proves the first part of the positive theorem
without any degree bound. The construction freely replaces $X,X'$.

**An exact relaxation, including overlapping shores.** Forget the
original rows. Choose any disjoint independent top transversals $Y,T$,
an independent $R$ outside $Y\cup T$ anticomplete to $Y$, and $q\in R$.
Use the same formula with $T$ replacing $D$ throughout. For any
independent $U$ off $T$, it is now necessary and sufficient that

1. $U$ hit all tops containing $q$,
2. $U$ hit all nears missing $Y\cup R$,
3. $U-\{q\}$ hit all nears containing $q$ and missing
   $T\cup Y\cup(R-\{q\})$.

Indeed $X\cup X'$ covers $T$ and $N[q]$. The only pair left without
automatic coverage is $xu$, giving test 1 by maximality. The triples
using $x,z$ together gain $q$ off $T$, and $xuw$ gains $q$ off $Y$.
The two triples $yuw,zuw$ reduce to test 2 since $Y\subseteq W$.
A lower miss on $xzuw$ gains $q$ to violate test 3, and removing
$q$ from any violating near recovers such a miss. In particular $q$
can be allowed in $U$ without inadvertently crediting it in test 3.
These are simultaneous tests on one row in one exterior.

## 4. The two-neighbour case and opposite witnesses

Suppose both lists are nonempty with common point $e$ of degree at
most two. By §3 we need only treat $N(e)$ meeting all four rows.
Disjointness of $D,D'$ and the retained matching then force
$$
           N(e)=\{h,g\},\qquad h\in A\cap D,\qquad g\in A'\cap D'.
$$
Use the fixed five rows of §1. Since a member of $F_0$ contains $e$
and meets $D'$, there is a $q\in D'-\{g\}$. For any such $q$ try
$$
 X'=(N(q)-N(e))\cup\{e\},\qquad W=(D'-\{g\})\cup\{e\}.
$$
The rows are independent, satisfy the disjointness tests and hit both
individual lists. Suppose an independent $b$-set of $K$ misses them.
It must contain $h$ or $g$ since otherwise it could gain $e$. If it
uses $u$, it omits $g$, hence contains $h$, which excludes $x$.
Its near part then misses $A',D'$, impossible off $e$. With $u$ absent
it can gain $q$ unless it sees $q$ in $\{h,g\}$, since $q$ is in $W$
and misses $x$. It cannot see $q$ via $g$ by independence of $D'$.
Thus a failure requires $qh\in J$. This argument allows $q\in A'$.

Trying every $q$ and reversing both indices, either we have repaired
or every point in $D'-\{g\}$ sees $h$ and every point in $D-\{h\}$
sees $g$. Now **every** independent $b$-set of $K$ missing $e$
is a top of $J$ containing both $h,g$. Indeed at least one occurs.
If only $g$ occurs the set misses $D$ and omits $u$. It cannot be
an exterior top, and using $x$ gives a member of $F_0$ missing $e$.
The other case is symmetric. Together $h,g$ exclude $x,u$.

For $l=a',c'$ put
$$
 B_l=\{j\in P:lj,\ gj\text{ are both marked in the opposite sign}\}.
$$
These are host-independent as common neighbours at the edge $lg$.
They are disjoint by K₄-freeness on $a',c',g,j$. Whenever $g$ is
the sole hit of the chosen $l$ row on a top, that top meets $B_l$.
Indeed adjoin $r,l$ in the original host. The sole chosen contact
$lg$ is marked through $a'c'g$, so the cap forces a triangle through
$l$ and two top points. Its internal top edge is opposite, so one
spoke is chosen, necessarily $lg$. The other spoke is opposite.
This is the local witness argument of
[04 §§2–3](https://github.com/Drefetr/open-math-agents/blob/457aa059d64c43eae3a9a307f44d8ac6e2f67cdc/RamseyRelative/Parallel/04-signed/README.md).
It never transfers an independent set to the other sign.

Every remaining top through $h,g$ hits $D'$ only at $g$. If
$h\notin B_{c'}$, take $X'=\{e\}$ and $W=\{e\}\cup B_{c'}$.
Otherwise $h\notin B_{a'}$, and take
$$
 X'=\{e\}\cup(A'-D'),\qquad W=\{e\}\cup B_{a'} .
$$
In either case the pool used avoids $h,g$ and avoids $D-\{h\}$
since those points see $g$ in $J$. Also $A'-D'$ avoids $h,g$.
All triangle and individual tests follow. In the second case a
remaining top missed by $X'$ has just the hit $g$ at $a'$, so again
the pool pays the joint test. This finishes the theorem.

**Two refinements.** To construct a repair one may first restrict the
exterior to the union of the lower traces on this sign, intersecting
every old row with it. Tops, nears and lower traces are unchanged, and
adding the omitted labels back with no new site contacts preserves
every test. Thus the positive degree bound may use just neighbours
occurring in a lower trace. For nonempty lists the common $e$ survives.
The opposite witnesses above lie in the very top that forces them.

Also, if $E=\{e\}$ with $pe$ marked, every member of either list
contains a $j$ with $pj,ej$ opposite. Insert $p$ and the two missing
endpoints. The only possible violation is a triangle at $p$, since
the missing endpoints have no chosen contacts to the near and their
mutual edge is opposite. Splitting forces the unique chosen spoke $pe$.
If both signs have distinct singleton rows $\{e\},\{j\}$ at $p$,
nonempty deficits on both would require opposite colours on the same
$ej$. At least one sign therefore has both lists empty. When both
signs have a disjoint shore, §2 settles that case. The shared bare
contact in [Host](Host.md) escapes this argument.

## 5. A compatibility correction to 05 §4

The three-centre formula there needs more than independence of the
centres. On the star with centre 0 and leaves $1,2,3$, plus isolated
$4,5$, put $b=5$, $B=\{4\},D=\{5\}$. The unique top is
$\{1,2,3,4,5\}$. The three leaves in order meet the stated hypotheses,
but the proposed $N(1)\cup\{2,3\}$ contains the edge $02$.
This is an abstract counterexample to the row formula under its
stated hypotheses. It says nothing negative about existence.
Require pairwise distances at least three between the centres, or
check independence of the displayed rows explicitly. This prevents
the common-neighbour conflicts and leaves the closed-neighbourhood
payments valid. The compatibility test in §2 above uses the double
open neighbourhood for exactly this reason.

## 6. Scope, verification and reproduction

**Paper proofs.** Sections 1–4 and [Host](Host.md) are mathematical
arguments. The host proof uses the existing probabilistic
[bare separation lemma](../../Components/Separation.md) for sufficiently
large $h$. The choices of classes, excluded pairs, witnesses to failure
and repairing rows are specified there. It does not give a small sampled
host. The minimum outside size in that family is two, so it makes no
claim of saturation.

**Outstanding implication.** Even in the singleton case with both
lists nonempty, the results leave the case in which at least three
neighbours of $e$ occurring in lower traces collectively meet all four
link rows and neither order yields the transversals or other tests above.
Full neighbourhood failure does not exclude a partial neighbourhood,
the three tests at the end of §3, or arbitrary assignments of all seven
rows. For a negative answer to universal free repair one must defeat
all assignments on both signs of the same host. The example explicitly
passes that repair. No claim is made about all signings or all live routes.

**Finite evidence.** The inputs are generated exhaustively by the two
standard-library scripts. Run with Python 3.10+ and assertions enabled
from the repository root. [Checks.txt](Checks.txt) contains the actual
Python 3.12.16 output.

~~~sh
set -eu
dir=RamseyRelative/Parallel/13-pivot
tmp=$(mktemp -d)
(
    python3 -B "$dir/core.py"
    python3 -B "$dir/check.py"
) > "$tmp/replay"
diff -u "$dir/Checks.txt" "$tmp/replay"
~~~

* [check.py](check.py) uses all labelled triangle-free exteriors of
  orders 3–5 with $b=\alpha(J)\ge3$ and all ordered independent
  $A,A',D,D'$ satisfying the two top and shore tests, retained
  disjointness and $D\cap D'=\varnothing$. For each legal $X',W$
  it compares §1 with the full independent-site formula. It tests
  every §2 neutral candidate and every additional nested $q\in D'$,
  comparing the two separate domains with actual extensions, including
  a direct check of the constructed rows on success. It also checks
  §3 for every common point with both lists nonempty and both applicable
  choices of $Y$. Independently, at orders 3–4 it compares the relaxed
  three tests with the site formula for every allowed $Y,T,R,q,U$.
  The inputs are abstract row data. Rejection counts concern individual
  pivots only.
* [core.py](core.py) constructs the boundary, $e,f$, the two cores
  and all extra $g$ of Host §2, without the large filler groups.
  It checks exact marking, splitting, K₄-freeness and the new
  incidences at core points. It enumerates the matched-slot choices
  and guard omissions at core sizes 31–32. It also checks the binary
  block rule for sizes 2–100, packet sizes $1,\lfloor n/2\rfloor,n$
  and blocks of seven, and the six-label example of §5.
  These controls neither generate the asymptotic hosts nor check
  the opposite-witness proof by finite enumeration.

**Lean.** No Lean formalisation is claimed here. No solver verdicts,
axioms or changes to endpoints or certificates are used.

**Provenance.** The refreshed
[research/rr-12-synthesis](https://github.com/Drefetr/open-math-agents/commit/c2abbfcc9dec9371162213c0e5f47e5d15284953)
was exactly `c2abbfcc9dec9371162213c0e5f47e5d15284953`, the reference,
so there were no intervening changes. Git transport failed TLS
validation. Work used an isolated sparse snapshot via the GitHub
connector and the full synthesis commit as the remote parent.
The separate 05 and 04 README snapshots linked in §§1 and 4 match
the blobs in [Sources.json](../12-synthesis/Sources.json).
The only destination is `RamseyRelative/Parallel/13-pivot/` on
`research/rr-13-pivot`.
