# Two bare contacts and a single exterior pentagon

**A comparison on both signs.** Suppose on each sign there is exactly one
pentagon through $e,p,f$, its connector is the **same unordered edge** on
both signs, and $e,f$ have no common neighbour in $M$ on either sign.
There is a triangle-free graph of order $N+1$ and independence at most
$C$. The direction of the path through the connector may reverse. There
may be arbitrarily many isolated vertices in either connector graph.

Here is the stronger one-sign result behind this statement. If the
connector $uv$ is unique and $e,f$ have no common neighbour in $M$,
failure requires **one of $u,v$ to see both ends of a missing pair**.
Under the same disjointness hypothesis, a single exterior pentagon
whose two internal vertices each see at most one link pays. This includes the case where both
endpoint deletions fail and erasing $uv$ also fails. Section 3 gives
explicit eleven-site constructions and a finite proof by incidence
types. It allows common neighbours in a further family.

The paper arguments below also pay every star without isolates, every
single edge with at most one isolate, and cases of arbitrary connector
graphs. They require no outside transversals, saturation, or criticality.
The general two-contact question remains open here. Section 7 gives
the residual tests.

## 1. Data and the smaller cap

Use the [alternating root](../../Alternating/Split.md) in a finite
K₄-free host of safe cap $C\ge4$. Forbid ambient bare edges and triangles
in safe sets and retain the ambient marking. On the $N$ terminal
vertices take a fixed signing splitting every surviving triangle. A
side $H$ contains its colour and all bare edges, so it is triangle-free
and its independent sets are safe. The root $r$ has one bare neighbour
$p$ and four marked neighbours inducing the alternating square. The
only other terminal neighbours of $p$ are $e,f$, both bare. In
particular $ef$ is absent. Write $P$ for the exterior after removing
the root, $p$ and the four links, and $J=H[P]$.

Work on one sign unless stated otherwise. Name the shores
$X=\{a,a'\}$ and $Y=\{d,d'\}$, with retained matching $ad',a'd$.
The exterior rows are $A,A',D,D'$. Put $b=C-1$ and $m=C-3$.
Use **all** independent sets of $J$ at sizes $b,b-1,m$ as tops, nears
and lowers. By the original safe insertions with $r$, $\alpha(J)\le b$,
each link row hits tops, and each shore union hits nears. Matched
rows are disjoint. These statements do not depend on which shore
retains the root spokes.

Put
$$
 M=H-\{r,p\},\quad K=M-\{e,f\},\quad
 S=N_M(e),\quad F_0=N_M(f),\quad B=S\cup F_0,\quad L=K[B].
$$
Every independent $C$-set in $M$ is a missing pair $a,d$ or $a',d'$
together with a near missing both rows, called a mixed near. Indeed
the matching allows at most two links and the row tests exclude all
other choices. Every such near uses $e$ or $f$ since otherwise $p$
could be added. Thus $|K|=N-4$ and $\alpha(K)\le b$. Strict inequality
pays by the disjoint union of $K$ and a pentagon. The two independent
sets $S,F_0$ cover $B$. Every edge of $L$ joins their exclusive parts
and represents one pentagon $e,u,v,f,p,e$. Include isolates in $L$.

We use the [four-cycle lemma](../../Folding/Critical.md#2-a-four-cycle-repair-and-rigidity-under-changing-one-vertex)
at order $N-3$ and cap $b$. Two different legal neighbourhoods for
one vertex, with the other graph fixed, pay. So do two disjoint closed
neighbourhoods, by attaching the four-cycle with opposite rows the
singleton and open neighbourhood of each centre. A deletable edge
gives the latter after erasure. In particular any two different
independent transversals of the $b$-sets of $K$ pay by adding one
vertex $z$. With just one such transversal, it must be maximal
independent, inclusion-minimal as a transversal, and every edge in
the completion must be critical, or a repair follows.

Every independent $b$-set $I$ of $K$ hits $B$ by adding $e,f$.
For a vertex cover $D_0$ of $L$, $B-D_0$ is therefore a candidate
exactly when no $I$ has $I\cap B\subseteq D_0$. We will use the following implication from
[Sides](../24-synthesis/Sides.md).
$$
 I\cap B=\{t\}\quad\Longrightarrow\quad
 (I-\{t\})\cup\{e,f\}\text{ is an independent } C\text{-set in } M .
$$
So $I-\{t\}$ contains a missing pair. The matching precludes a third
link, and $t$ cannot see both members of either shore. We call $I$
private for $t$ in $B$.

We may assume both mixed families are nonempty by [Split §1](../../Alternating/Split.md).
If the mixed nears on either sign have any common point,
[18 §1](https://github.com/Drefetr/open-math-agents/blob/b2ed23ecf1c17f363a1ac2102491b85476630755/RamseyRelative/Parallel/18-blocked/README.md)
pays. Thus on each remaining sign there are mixed nears using just
$e$ and just $f$ of the two contacts. They may use different pairs.

## 2. Preliminary reductions and the two-sign conclusion

* If a link $w$ is isolated in $L$, give it both contacts $e,f$.
  This is triangle-free. A common neighbour of $w$ and a missing
  contact would be a neighbour of $w$ in $B$. All old top and
  same-shore hits survive. The missing pair containing $w$ now has
  no mixed near since every old one met $\{e,f\}$. Apply Split §1
  to these rows. The same works for a link outside $B$ with no
  neighbour in $B$.
* If $|S|\le1$, delete $e,p$ and the member of $S$
  (use any link when $S$ is empty). The remainder has
  cap $b$ by adding $e$. Interchanging the two root-spoke colours
  before deletion still splits every triangle, so gives two distinct
  neighbourhoods of $r$ on the same remainder. At most one link
  was lost. The four-cycle lemma applies. Likewise $|F_0|\le1$
  pays. Hence every nonempty star **without isolates** pays, since
  its centre is alone on one side. A link-centred star with any
  isolates already pays by Sides.

Suppose now $L$ has just one edge. If either end is a link, use Sides.
Every other link in $B$ would be isolated, so assume $B$ avoids the
links. Write $uv$ for the edge, $u\in S$, $v\in F_0$. If neither
endpoint is private, $B-u$ and $B-v$ both work. In particular this
pays when each sees a whole shore.

Assume $S\cap F_0=\varnothing$ and neither endpoint sees a missing
pair. The link neighbours of each endpoint form an independent set
in the matching, so each sees at most two links, and two must be
shore mates. No link sees both endpoints. If both see two the
preceding paragraph applies. All remaining possibilities are covered
by §3. Thus failure forces a double incidence at a missing pair.

**Coupling.** If the same connector occurs on both signs it is bare.
Under the hypotheses of the opening theorem, failure would give a
missing pair seen by one connector endpoint on each sign. The two
pairs share exactly one link $w$, since the missing matchings are
complementary. If the same endpoint sees $w$ on both signs, its edge
to $w$ is marked through the other link of the pair, so cannot occur
twice. If different endpoints see $w$, it forms a triangle on the
bare connector. This proves the comparison. No trace has changed signs.

## 3. Eleven sites for the single connector

Here $B$ misses all links and $uv$ is the only connector. Keep
$Q=P-\{e,f,u,v\}$ with its induced graph. The eight labels of $M-Q$
in order are
$$
             a,a',d,d',e,f,u,v\qquad (0,1,2,3,4,5,6,7).
$$
Their rows on $Q$ are denoted, **locally in this section**, by
$A,A',D,D',s,t,U,V$. In particular $s=S-u$, $t=F_0-v$.
Set $R=s\cup t$, $W=s\cap t$, $H_A=A\cup A'$, $H_D=D\cup D'$.
The row $R$ is independent because the unique connector was removed.
The old edges among the eight labels are $03,12,46,57,67$ and the
extra incidences specified below.

Use new sites $0,\ldots,9,\mathtt a$ (last digit ten). The table
specifies **all** their internal edges and rows. Write $-$ for set
difference, with multiple subtractions read from the left.
The first row of the table applies to three cases. It permits
$W\ne\varnothing$ provided $W\cap H_D=\varnothing$. The other cases
here take $W=\varnothing$. Put
$$
 T_6=s-W-(H_A-H_D),\qquad T_8=t-W-H_A-H_D .
$$

| Case | Extra old edges | New edges | Rows in site order |
|---|---|---|---|
| shore, one, both | none, or 06, or 06 16 | 03 08 12 18 25 35 49 4a 58 59 67 68 69 7a 8a | $A,A',D,D',R,R-H_D-T_8,T_6,R-T_6,T_8,U,V$ |
| three | 06 16 27 | 03 04 09 13 27 2a 37 3a 47 59 5a 68 69 79 8a | $A,A',D,\varnothing,D',R,s,\varnothing,t,U,V$ |
| mates | 06 17 | 03 07 08 12 15 19 2a 36 48 49 56 57 58 69 6a 79 7a 8a | $A,A',D,D',R,s-A',t-D',t-A,U,V,s\cap A'$ |
| match | 26 17 | 04 07 13 14 17 1a 23 27 59 5a 68 69 78 79 8a | $A,\varnothing,A',D,D',R,s,\varnothing,t,U,V$ |
| mixed | 06 27 | 05 08 09 14 15 17 1a 23 24 37 3a 48 49 69 6a 78 79 8a | $A,A-s-V-(D-t),A',D,D-t-U-(A-s),D',R,s-D,t-A,U,V$ |

Relabel by exchanging shores, interchanging the two missing pairs,
or reversing $e,u,v,f$. For one endpoint with two same-shore neighbours,
the other has zero or one neighbour after the single-hit test in §2. This gives **both** or **three**. For two singleton incidences
the links are mates, a retained match or a missing pair. The zero
and one incidence cases give **shore** and **one**. This proves
exhaustion for the claim of §2. The checker also enumerates these
35 labelled incidence patterns using both endpoint orders.

### Finite proof of the table

Here is the entire mask criterion, implemented independently of table
discovery in [check.py](check.py). A type is a subset of the eight old
labels recording which of their rows contain an exterior point in $Q$.
Use all 256 subsets, rejecting those containing an old edge, $47$ or
$56$. The last two would give a second connector through $v$ or $u$.
For types containing $45$, enforce the stated restriction on $W$.
Every actual point has an allowed type, including points in no rows.
Repeated points of one type require no extra test because all row
operations are Boolean set operations.

Check triangle-freeness among sites, disjointness of the type sets
on every site edge and containment of every row in an old row or $R$.
For each independent set $I$ of $k\ge2$ new sites, mark an old label
available if **every** allowed type in its row is covered by the union
of the new rows on $I$. Among the available labels there must be an
old independent set $Z$ of size $k-1$ satisfying
$$
 Z\cap\{4,5\}=\varnothing\quad\text{or}\quad
 Z\cap\{0,1,2,3\}\notin\{\{0,2\},\{1,3\}\}.
$$
The check enumerates every site subset and tries every such subset of
available labels until it finds a witness. For example, in **match**,
sites $0,1,2,5,6$ cover old labels $0,1,4,5$, which can be used
together by the shore test.

Indeed any exterior set compatible with $I$ is compatible with $Z$.
With $Z$ it lies in $K$ or cannot be a $C$-set of $M$ by §1. So its
size is at most $b-(k-1)$. Sizes zero and one of $I$ follow from
$\alpha(J)\le b$. This gives cap $C$ at order $|Q|+11=N+1$.
This proof checks all ranks, including site sets of size five. It
uses no assertion of safety for the edited graph. A Boolean solver
helped find tables in scratch. The universal verification uses only
the explicit rows and finite loops, with no solver call or negative
search conclusion.

## 4. Isolates, a duplicated vertex and actual witnesses

This is a separate paper construction for **arbitrary** $L$. First
suppose $B$ avoids the links. Take any $x\in P-\{e,f\}$ with
$N_K(x)\cap B=\varnothing$. This includes every isolate of $L$.
Work over $K-x$ and put
$$
 U=N_K(x),\qquad S_x=S-x,\qquad F_x=F_0-x .
$$
The row $U$ hits its independent $b$-sets by adding $x$. Attach a
five-cycle $012340$ and a sixth vertex $5$ adjacent just to $1,4$.
Use rows
$$
 S_x,\quad U-X,\quad X,\quad Y,\quad U-Y,\quad F_x.
$$
They are independent, disjoint on the edges, and the order is
$N-5+6=N+1$. Here and below a pair of sites must exclude every
independent $b$-set of the base and a triple every $(b-1)$-set.

* Sites $0,5$ together exclude all $b$-sets by adding $e,f$.
  Either of them with either shore does so by adding the corresponding
  contact, since a $C$-set in $M$ must contain both shores' representatives.
  Pair $14$ uses all of $U$.
* The only triples are $025,035$. A missed $(b-1)$-set could gain
  $e,f$ and would lack a required shore. No four-set is independent.
* The only tests left are $13,24$. Thus failure requires, up to
  interchanging the shores, an independent $b$-set $I$ in $K-x$ with
  $$
   \varnothing\ne I\cap U\subseteq X,\quad I\cap Y=\varnothing,
   \quad I\cap S_x\ne\varnothing,\quad I\cap F_x\ne\varnothing .
  $$
  The last two follow by adding the missed contact as above.

In particular any such $x$ **off the links** (no link neighbours)
pays. A single connector with only one isolate also pays, regardless
of that isolate's link neighbours. Indeed $S_x,F_x$ would be the
two adjacent connector endpoints. With no isolate use §2. These
results need no condition on how many of the endpoints are private.

The displayed witness has a sign constraint. The set $I+x+p$ exceeds
the safe cap. Its only chosen edges are from $x$ into $I\cap X$.
Thus some such edge $xw$ is bare or there is a triangle $xwh$ with
$h\in I\cap P$ and $xh,wh$ both opposite. Indeed the shore is
host-independent so two of the chosen edges cannot belong to the
same triangle. This is a witness **on the failed test**.

### Using the mixed nears themselves

Keep the same six sites, now with both rows $1,4$ equal to $U$.
Replace $X,Y$ at $2,3$ by disjoint independent subsets of $K-x$
off $U$, each meeting every $C$-set of $M$ avoiding $x$.
The same proof works, with $13,24$ automatic. It suffices to hit
those $C$-sets by their parts in $K-x$. This permits the following
explicit exchanges. Rows in the table are intersected with $K-x$.

| Link neighbours of $x$ | Row 2 | Row 3 |
|---|---|---|
| $a$ | $\{a'\}\cup(D'-A'-U)$ | $\{d,d'\}$ |
| $a,a'$ | $\{d\}\cup(A-D)$ | $\{d'\}\cup(A'-D'-A)$ |
| $a,d$ | $\{d'\}\cup(A'-D'-U)$ | $\{a'\}\cup(D'-A'-U)$ |

These exhaust nonempty patterns up to symmetry. Independence follows
by subtracting the row of the included link. In the middle line
$U$ misses $A,A'$ by triangle-freeness. The last subtraction of
$A$ makes the two parts disjoint there and costs nothing on a
mixed near missing $A,D$.

In the first line only the $a,d$ family needs an exterior hit,
from $D'$. In the second line each family needs one hit, from the
opposite $A$ row. In the last line the $a,d$ family needs hits from
both $A',D'$. These rows necessarily hit before subtraction by the
same-shore near test. Hence up to renaming, failure forces an actual
mixed near $Q_0$ missing $A,D$, avoiding $x$, with
$$
        \varnothing\ne Q_0\cap D'\subseteq A'\cup U .
$$
In the middle line a hit in $U$ is impossible by the disjointness
above, even after renaming. In the other two lines $x$ sees $a$
after this renaming, so a hit $h$ in $U$ gives the chosen four-cycle
$x,a,d',h,x$. Otherwise every
$D'$ hit is a centre in $A'\cap D'$. Insert $r,d,d'$ into $Q_0$.
The cap forces a triangle $d'hj$ with $h\in Q_0\cap D'$, $j\in Q_0$,
and $hj,d'j$ opposite. Indeed the $D'$ hits are marked via $a'$,
the part without $d'$ is safe, and a triangle at $d'$ against the
trace needs a chosen spoke. The other exterior endpoint cannot see
$a'$ by K₄-freeness, so cannot be another chosen hit. In particular
$j$ is off all four chosen rows. This is the selector phenomenon of
[17 §§2–4](https://github.com/Drefetr/open-math-agents/blob/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology/README.md)
on a mixed near. The near is lost on the other sign.

## 5. Exterior-centred stars and private witnesses

Let $L$ have all its edges through $u\in S-F_0$ in the exterior.
Assume $B$ avoids the links and $u$ has no link neighbour.
On $K-u$ use $U=N_K(u)$, $T=B-u$, $S_u=S-u$. The row $T$ is
independent. Use the five-cycle above but **isolate site 5**.
Take rows
$$
 S_u,\quad U\cup Z_1,\quad X,\quad Y,\quad U\cup Z_4,\quad T\cup Z_5 .
$$
Allow any enlargements preserving independence and disjointness
along the cycle. In particular $S_u$ misses $U$ by triangle-freeness.

All pairs pass. The two rows containing $U$ hit all $b$-sets by
maximality, $S_u$ or $T$ with a shore works by adding $e$ or $f$,
and $T$ alone hits every $b$-set in $K-u$ by the $B$ test.
Triples are exactly $025,035,135,145,245$. For $025,035$ an
avoiding $(b-1)$-set gains $e,f$, and for $135,245$ it gains $u,f$,
contradicting the missing shore in each case. For $145$ the sets
still to hit are exactly
$$
       I-\{u\}\quad (I\text{ independent of size }b
                         \text{ in } K,\ I\cap B=\{u\}).
$$
Indeed avoiding $U,T$ permits adding $u$, and the converse holds.
Thus arbitrary simultaneous supplements $Z_1,Z_4,Z_5$ need only
hit this one list. There is no independent four.

For example put every member of $Y$ with no neighbour in $U$ in
$Z_1$ and every such member of $X$ in $Z_4$. This is legal since
$S_u$ contains no link. So failure forces a private $I$ whose
missing pair has **both** links at distance two from $u$ in $K$.
Each $t\in S_u$ also forces $I-\{u\}$ to meet $N_K(t)$ by
maximality of $I$ and $tu$ absent. Such hits can be used in the
same supplement test. In particular a single successful cover
$B-u$ suffices here even without a second candidate.

For a general star with centre $u$, the other natural cover deletes
all leaves. Failure of that row requires a $b$-set with its nonempty
$B$ hits confined to the leaves. These hits need not be singletons.
For a matching or forest use every vertex cover as in §1.
If a candidate $T$ exists, a point outside $T$ with no neighbour in
it already gives a second candidate. If $T=B-u$ for a star, every
retained link or same-shore overlap $x$ must have a private maximum
for $T$ containing $u$ by the single-hit rule. Thus $x$ misses $u$.
In the completion $K+z(T)$, if $u,x$ have no common neighbour in $K$,
replace $xz$ by $xu$. Every newly possible $(b+1)$-set after erasing
$xz$ would contain $z$ and a private maximum at $x$, hence $u$.
The replacement bars it and gives a second completion at $x$.
Consequently failure also requires a common neighbour of $u,x$
outside $B$ (a second edge incident to $x$ in $L$ is impossible).

## 6. Erasing multiple connectors and comparing signs

**All connectors.** If $\alpha(K-E(L))\le b$, the comparison follows,
where $K-E(L)$ deletes edges only. We also allow the following
alternative to this erasure. Take a triangle-free $K^*$ at cap $b$
which keeps the exact matching on the links, agrees on $K-B$ and
makes $B$ independent. In the erasure case write $K^*=K-E(L)$,
even if an edge of the matching was erased. Attach $z$ with row $B$.
This works since $K-B$ has no $b$-set. A $b$-set with sole $B$
hit $x$ still gives an old mixed $C$-set by removing $x$ and
adding $e,f$. For erasure alone such a set was already independent
in $K$ since it uses at most one vertex of $B$, so §1 applies
directly. For the alternative the unchanged matching precludes
three links, and the old mixed pair precludes a new same-shore
overlap as the sole hit. Hence no link or same-shore overlap in
$B$ can be a sole hit. If present, erase its incidence to $z$ and
apply the four-cycle lemma. Otherwise $B$ misses all links. If
a shore has no overlap in $K^*$, its two links have disjoint closed
neighbourhoods in the completion. Here we keep the exact matching
on the links. An overlap outside $B$ is an original overlap off
$B$, which pays by [Sides §3](../24-synthesis/Sides.md) on the
original sign.

**All but one.** Suppose $B$ avoids the links. For a specified
connector $uv$ erase every other connector in $K$ to form $K^*$.
If $\alpha(K^*)\le b$, §3 applies whenever the retained edge
and common contacts fit a table row. In fact one may also erase
incidences from common contacts $S\cap F_0$ to links, subject to
the same cap test and using the new incidence types. In the proof
of §3 use $K^*$ inside $M$ with the old $e,f$ rows. An independent
set containing either contact cannot exploit any erased edge. Each
erased connector has a neighbour of each contact among its ends,
and an erased link incidence uses a neighbour of both. Thus such
a set is old. The other sets lie in $K^*$ and use its checked cap.
This justifies the rank tests without extrapolating any old safety
property to arbitrary edits.

For instance, in a matching of two connectors with both eligible
and no common contacts, failure forces **each edge separately**
to be critical at cap $b$ in $K$. More generally a failed erasure
test supplies a $(b+1)$-set in the graph after erasure. If it uses
just two $B$ points and the erasures were only connectors, those
points are the ends of a deleted edge and deleting either one
gives an old private witness with the same remainder.

**Actual triangles.** For any such $(b+1)$-set add $p$ in the
host. It now exceeds $C$. Some erased edge on the set must be
bare, or a triangle there must use at least one erased edge,
because the remaining chosen edges are absent. In particular if
$uv$ is the sole connector and marked, an unsuccessful comparison
requires an independent $(b+1)$-set in $K-uv$ containing
$u,v,w$ with $uw,vw$ both opposite. All three vertices of this
triangle survive in the terminal set.
When only connector edges are erased and they form a matching,
a triangle cannot use two erased edges. For a general forest that
last inference need not hold.

One can also reassign marked edges incident to $B$ inside $K$,
retaining the matching and bare edges and splitting every triangle
in $K$. Every independent set of the resulting side extends safely
by $p$ in the original host since $p$ has no neighbour in $K$.
Thus any such reassignment making $B$ independent qualifies as
$K^*$ above. For a star of marked connectors, one sufficient test changes
only spokes at its exterior centre $u$. In the ambient link of $u$
inside $K$ force **every ambient spoke from $u$ to $B-u$**
opposite, including those to original isolates. Otherwise an edit
could create a new connector. Each opposite link edge requires
at least one chosen spoke, and each chosen edge forbids
two chosen spokes. Bare spokes are isolated there. Propagating
from the exclusions is exact as in [Transversals §2](../../DegreeThree/Transversals.md).
An obstruction is an odd walk between forced neighbours, possibly
the same one, starting and ending with opposite edges and alternating
with chosen edges. Indeed a conflict joins two implications by
reversing and negating one path. Without a conflict keep the forced
values and the old values on untouched variables. Any newly violated
clause would have propagated. A bare connector cannot be forced out
by this argument.

## 7. What one candidate buys and the first remaining case

Here is an additional **one-candidate theorem**. Let $B$ miss the
links, let $S\cap F_0=\varnothing$, and let all edges of $L$ be
incident to $u\in S$. If $u$ is not a same-shore overlap and
$T=B-u$ is successful, the comparison follows.

Indeed add $z$ on $T$. Failure forces an overlap on each shore,
since otherwise its links have disjoint closed neighbourhoods.
An overlap outside $B$ pays by Sides §3. Thus take
$x\in A\cap A'$ and $y\in D\cap D'$ in $T$. Each has a private
$b$-set for $T$, necessarily containing $u$ by the single-hit rule.
Such a set cannot contain a mixed pair since it contains an overlap.
So it meets $F_0$ by adding $f$ otherwise. Since $u\notin F_0$,
the private point itself must lie in $F_0$. Consequently $x,y$
both see $f$ and neither sees $e$.

For completeness the [18 §1](https://github.com/Drefetr/open-math-agents/blob/b2ed23ecf1c17f363a1ac2102491b85476630755/RamseyRelative/Parallel/18-blocked/README.md)
exchange now works off **both** contacts. With open neighbourhoods
in $J$ put
$$
 P_X=\{y\}\cup(N(x)-(N(y)\cup\{f\})),\qquad
 P_Y=N(y)-\{f\}.
$$
They are independent and avoid their respective shore unions and
both contacts. A missed top omitting $f$ gains $y$. In one containing
$f$, replace $f$ by $x,y$, nonadjacent by triangle-freeness at $f$.
Thus their union hits all tops. Attach a three-vertex path to $M$
with rows $X\cup P_X,\{e,f\},Y\cup P_Y$. Each row excludes all
$C$-sets of $M$. Using both ends leaves only the exterior off a
top transversal. This gives cap $C$ and order $N-2+3$.

**Consequences for a single connector.** In the disjoint-neighbourhood
case a failure therefore needs **both** private witnesses. Indeed by
§2 some endpoint sees a missing pair. Neither endpoint can then see a
whole shore, since the two endpoints cannot share a link. Apply the
one-candidate theorem from each end. Label the double incidence
$u\sim a,d$. The private witness at $u$ uses $a',d'$, and deleting
$u$ from it and adding $e,f$ gives a mixed near with both contacts
after stripping the links. The other endpoint can only see a subset
of $\{a',d'\}$. If nonempty, its private witness must use $a,d$.
If empty, §5 forces a private witness with both its links at distance
two from $v$. Additionally $uv$ must be critical in $K$ by §6.

There is a further necessary condition on the double incidence.
**At least one double endpoint must have an opposite triangle witness
for each of its two link spokes.** Otherwise, at each double endpoint
select one of its two spokes with no such witness and recolour it
opposite. Each spoke is marked via the missing pair. The selected
edges are disjoint, since $u,v$ cannot share a link neighbour, so
no triangle contains two of them. No new monochromatic triangle
arises. The chosen exterior, connector, matching and contact
neighbourhoods are unchanged, and now no double incidence at a
missing pair remains. Applying §2 to the new good signing pays.
For a forced endpoint $u$ seeing $a,d$, the two witnesses lie in
$P$. A witness at $a$ has opposite edges to $u,a$ and cannot see
$d$ in the host by K₄-freeness. The symmetric witness at $d$ is
therefore distinct. This uses a new signing only to exhibit a
sufficient repair, without any inference that other trace lists
stay fixed.

The smallest remaining shape **by these necessary tests on one
sign** has one connector and at least two isolates, hence at least
four points of $B$. With exactly four and disjoint neighbourhoods
there is one isolate on each side by §2. Each isolate has a link
neighbour and must pass the trace and actual-witness tests of §4.
In particular the isolate on the $e$ side needs a $b$-set in §4
containing $u$ and the isolate on the $f$ side, since $uv$ is an
edge. The reverse also holds. With common neighbours, at least
one endpoint still needs a private witness. If neither endpoint
sees any link, failure requires the common neighbours collectively
to see both shores by the first table row. The tests are necessary
only. No claim of simultaneous realisability or minimality among
actual comparison obstructions is made.

The first missing implication in the disjoint case is to repair
that double incidence and its two private witnesses when the other
sign does not supply the same sole connector under the opening
hypotheses. With common neighbours the table does not settle all
link patterns. In particular the unrestricted comparison for
arbitrary $L$ remains open. These statements refer to the two sides
of **one** signing on the given terminal set. A successful construction
on either side pays once, independently of shore order. A failed
test says nothing about all other signings or live deletion routes.
There is no iteration or numerical endpoint claim.

## 8. Controls and provenance

**A genuine signed example.** [example.py](example.py) gives the full
edge list. All 19 vertices are terminal, $C=8$, root 17 and $p=18$.
The links are $0,1,2,3$, $e,f=4,5$, $u,v=6,7$. The exterior contains
the cycle $4,6,7,5,9,10,8,4$. The two isolates of $L$ are $8,9$,
adjacent to links $0,1$ respectively. The sole connector is bare.
On plus both mixed families occur, their combined intersection is
empty and all three nonempty contact subsets occur. Put
$$
             W_0=\{0,2,10,12,14,15\}.
$$
Both $W_0+6$ and $W_0+7$ are private $b$-sets, so **every** cover
deletion fails on plus. Also $W_0+6+7$ witnesses failure of the
whole connector erasure. Yet **shore** applies. The script independently
tests ambient markings, K₄-freeness, signing, the safe cap, all plus
tops and nears, the private sets, and triangle-freeness and independence
of the materialised output. The example illustrates the need to go
beyond covers. It has no assumed outside blockage and is no extremal
or live-route example.

**Replay** from the branch root with assertions enabled (tested with Python 3.12.16).

```bash
cd RamseyRelative/Parallel/30-pentagons
python3 -B check.py
python3 -B example.py
```

Expected output follows.

```text
shore types 49 independent by size 1 11 40 61 37 5
one types 46 independent by size 1 11 40 61 37 5
both types 44 independent by size 1 11 40 61 37 5
three types 37 independent by size 1 11 40 62 43 11
mates types 39 independent by size 1 11 37 48 21
match types 39 independent by size 1 11 40 61 37 5
mixed types 39 independent by size 1 11 37 48 21
labelled patterns without a double at a missing pair: 33 by tables, 2 by single-hit rule
example N 19 C 8, plus tops 7 nears 56 mixed 4 4 output 20 alpha 8
```

Section 3 is a finite verification of universal attachment rules.
The other proofs are paper arguments. The example is finite evidence
for its stated properties only. There are no new Lean results.

**Source.** Refreshed [research/rr-24-synthesis](https://github.com/Drefetr/open-math-agents/tree/11e151991283a453d6fa95bc38288f297f328b7a/RamseyRelative/Parallel/24-synthesis)
at `11e151991283a453d6fa95bc38288f297f328b7a`, identical to the
reference. Earlier reports were read separately at the pinned SHAs
[17](https://github.com/Drefetr/open-math-agents/tree/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology)
and [18](https://github.com/Drefetr/open-math-agents/tree/b2ed23ecf1c17f363a1ac2102491b85476630755/RamseyRelative/Parallel/18-blocked).
The two reports and [17's example](https://github.com/Drefetr/open-math-agents/blob/e018e9ce30eaae382636da1aa6ee270a8fc7ea22/RamseyRelative/Parallel/17-topology/Example.md)
matched their entries in [Sources.json](../24-synthesis/Sources.json).
In particular the blocked-contact example there has its own positive
packings. Neither its trace lists nor its cap were used in the proofs
here.
