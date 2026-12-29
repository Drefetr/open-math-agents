# How large can an obstruction to the five free rows be?

**Partial answer.** On one good signing, resistance on all eight orders implies
$|P|=O(\Delta^5)$, where $\Delta$ bounds the two **exterior** maximum degrees.
In fact all but $O(\Delta^4)$ exterior labels must each lie on eight specified
triangles involving link contacts, four in each colour pattern. Sections 2–4
give finite inequalities and constructive repairs. Neither statement needs
saturation, criticality or even the two outside-transversal hypotheses.

This rules out constructions with $\Delta=o(|P|^{1/5})$ regardless
of the near and lower lists. [Triangles.md](Triangles.md) gives a new
high-degree family with all eight triangles at all but 674 exterior
labels, yet both empty rows suffice on every order.
A separate result in §5 applies at arbitrary degree
when contested contacts have replacements, including two interchangeable
copies. The [finite replay](#6-finite-replay) gives eight repairs on the
160-label host of 21 and checks the second method on its doubled exterior.

I do not have a genuine obstruction or a proof of universal sufficiency.
The first open implication is whether the focus hypotheses force a full
repair on at least one order **even when the centre tests below fail**.
The necessary conditions are tests on the input. Failing to find their
witnesses for a repair does not certify resistance. The quantifiers concern
one boundary and one terminal signing. The claims do not exclude other signings, other live routes or
an unrestricted Ramsey comparison.

## 1. Setup and the two supports

Use [Split](../../Alternating/Split.md) and [Seven §1](../../Private/Seven.md).
In a finite K₄-free host a safe set contains neither a bare edge nor a
triangle. Its size is at most $C\ge4$. Determine markings in the full
ambient graph. On the terminal set of size $N$, split every triangle with
one signing and keep all ambient bare edges in both sides. Independent
sets in a side are safe. Remove the root, its sole bare neighbour $p$
and its four marked neighbours inducing the alternating square. Write $P$
for the remaining labels and $J$ for one signed exterior. All distances
and neighbourhoods in a single sign use **the entire $J$**. Write $N(S)$
for the union of open neighbourhoods, $N[S]=S\cup N(S)$.

Set $b=C-1$, $m=b-2$. Adjoining the root gives $\alpha(J)\le b$. Tops,
nears and lowers are all independent sets of sizes $b,b-1,m$. With
link labels $a,a'$ and $d,d'$ in the two shores, name their signed rows
$A,A'$ and $D,D'$ so the retained matching is $ad',a'd$. Let $E$ be
the signed row of $p$ and $Z=P-(A\cup A')$. Each link row is independent
and hits every top, each shore union hits every near, by safe insertion
of the root with one link or both shore mates. A near missing $A,D$
must meet $E$ by inserting $p,a,d$ on this side. The focus hypotheses
are a bipartite top transversal in $Z$ and no independent one, on each
shore of each sign. The extra choice of order within a shore gives eight
ordered problems.

Use rows $(A,Y,A',U,V,W,T)$ and edges $xy,yz,zv,yt,uv,vw,wt,tu$.
All rows must be independent and disjoint along edges. Let $K=U\cup W$
and $B=V\cup T$. The remaining exact tests are as follows.

| Rank | Each union in the right column must hit every trace |
|---|---|
| Top | $K,\ Y\cup U,\ Y\cup W,\ Y\cup V,\ B$ |
| Near | $K\cup A,\ K\cup A',\ K\cup Y,\ B\cup A$ |
| Lower | $K\cup A\cup A'$ |

Indeed the pairs not paid by anchors are $uw,yu,yw,yv,vt$. The triples
containing $x,z$ use the shore guarantee. The others are $xuw,zuw,yuw,xvt$.
The only four-set is $xzuw$ and there is no larger independent set.
For each site set the largest completion uses the independence number
outside its row union. Thus the table proves the cap in the new
triangle-free graph of order $N+1$ with $J$ induced. It uses no safety
claim about rewired independent sets.

In particular $B,K$ are disjoint bipartite supports, and
$\alpha(J[B\cap Z])\le m-1$. Both $D\cup E$ and $D\cup A'$ pass all
uncoloured $B$ tests, by the mixed-near and shore guarantees respectively.
Even $A'$ alone passes them. For the uncoloured tests take $K=N[q]$
for $q\in Z$ and $B=N[r]$ for $r\in P-A$ at distance at least three
from $q$. These are bipartite and disjoint. A missed top gains its
centre, a missed anchor-near gains its centre off that anchor, and a
missed lower in $Z$ gains $q$ off both. Here the $Y$ tests and row
colours are not yet imposed. We next obtain actual rows.

## 2. Three centres with a top cover

Let $Y_0\subseteq Z$ and $V_0\subseteq P-A'$ be independent separately,
with $Y_0\cup V_0$ hitting every top. Put
$$
 Q=Z-\bigl(N(Y_0)\cup N[V_0]\bigr).
$$
**Lemma.** If $Q$ has three points $q,s,t$ pairwise at distance at least
three, the following rows work.
$$
\begin{array}{c|ccccc}
 &Y&U&V&W&T\\ \hline
 &Y_0\cup\{q,s\}&N(q)\cup\{s\}&V_0\cup\{t\}&N(s)\cup\{q\}&N(t)
\end{array}
$$

Open neighbourhoods are independent. Pairwise disjoint closed
neighbourhoods make the opposite centre legal in each of $U,W$ and
separate them from $T$ and $t$. The definition of $Q$ keeps $V_0$
off $K$ and $T$ off $Y$, and preserves independence of $Y,V$.
In particular $Y_0$ is allowed to contain centres.

* $Y\cup V$ retains the given cover. $Y\cup U,Y\cup W,B$ contain
  $N[q],N[s],N[t]$ respectively, and $K=N[q]\cup N[s]$. This pays
  every pair by maximality.
* A near missing $K$ gains both $q,s$, exceeding $b$. A near missing
  $A\cup B$ gains $t$ to a top off $A$.
* A lower missing both anchors and $K$ gains $q$ to a near off both
  anchors.

This changes the row covering tops at the same time as it installs the
two neighbourhoods in $K$. It is important that $q,s$ need not avoid
the old row $D$. For **any** independent top transversal $L$ off $A'$,
take $Y_0=L-A$, $V_0=L\cap A$. Then $Q$ contains
$(L\cap Z)\cup(Z-N[L])$. In particular three separated points in
$D-A$ suffice, without a hypothesis on mixed nears. Compare the
fixed-$V,T$ and two-centre tests of
[16 §3](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/README.md).

**Consequences for the earlier plants.** In [Matching](../24-synthesis/Matching.md)
choose the $F$ pool of link $d$. Its $n=h^{20}$ labels lie in $D-A$.
The full signed exterior maximum degree is $O(h^3)$ by
[16, Separation §§3–4](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Separation.md).
Two radius-two balls cover only $O(h^6)$ points. Thus §2 works on all
eight orders even without using the reserved points. The exponential
family forces a miss when $T$ is empty. With $T=N(t)$ a near avoiding
$A,V,T$ would extend by $t$, independently of all matching choices.
Matching already gives the sharper singleton $T$ and an extension of
each unchanged side.

The same test works on **both** families of
[15 §§2–5](https://github.com/Drefetr/open-math-agents/blob/6ffb64189c5b13884111468b3f4497d4f8a77c31/RamseyRelative/Parallel/15-three/README.md).
Use ordinary $T_d$ points away from bulk representatives, designated
targets and the special string and $q$ assignments. There are
$2h^{20}-o(h^{20})$ such private labels with no prescribed exterior
edges. The sampled edges have maximum degree $O(h^3)$. Even if a
sampled neighbour has huge prescribed degree, its edges back to
this candidate set are **all sampled**. Thus a ball about a candidate
meets the set in $O(h^6)$ points, counting common neighbours anywhere
in $J$. This bypasses the exceptional forced $V$ and the conflict for
$U,W$ in family II. It also tolerates any further planting preserving
the original hypotheses and this packing, however many traces it adds.

## 3. An absolute bound using both signs

Take $\Delta\ge1$ bounding both exterior degrees. Define
$$
 k=2(1+\Delta(\Delta-1)),\quad f=2(1+\Delta^2),\quad
 l=(1+\Delta)k,\quad h=k+\Delta l,\quad
 z=f+(1+\Delta)l+\Delta h.
$$
**Theorem.** If all eight problems fail on the same signing, then
$$
 |P|\le z+2h+4k .
$$
In particular the edit succeeds on some order in any family with
$\Delta=o(|P|^{1/5})$ for sufficiently large $|P|$.

In a failed order each $Q$ from §2 lies in two radius-two balls centred
in $Q$, by taking a maximal separated subset. Its size is at most $f$.
Any independent subset of $Q$ has size at most $k$, by taking the
centres inside that subset instead and omitting distance one in the
count. This applies also to disconnected graphs, with infinite distance
allowed.

Fix $d$ and the sign. Write
$$
 X=A\cap D,\qquad R=D-A,\qquad
 \bar X=\bar A'\cap\bar D,\qquad \bar R=\bar D-\bar A'.
$$
Bars mean rows on the **other sign at the same labels**. The missing
partner of $d$ there is $a'$. Thus $R\subseteq Z$ and $\bar R$ is
outside the anchor union on the other sign. Applying §2 with $L=D$
and its opposite-sign counterpart gives $|R|,|\bar R|\le k$. These
bounds use two orders. We have them at every link.

**A second top cover.** In the current sign set
$$
 Y_0=\bar X\cap Z,\qquad V_0=R\cup(X\cap N_{\bar J}(\bar R)).
$$
Here $Y_0$ is independent even in the host as a subset of the common
neighbours of adjacent links $d,a'$. Its contacts to these links are
marked in the opposite sign, so it misses $D$ and $A'$. Also
$V_0\subseteq D$ and $|V_0|\le l$.

Take any current top $I$ missing $R$. All its contacts at $d$ on
this sign lie in $X$ and are marked by the triangle with $a$. Adjoining
the root and $d$ to $I$ exceeds the safe cap. There is no bare conflict
and the root sees no exterior label. Hence a triangle $dxy$ has both
$x,y\in I$. Its exterior edge has the other sign, and splitting gives
a current spoke, say $dx$, so $x\in X$. The point $y$ cannot see $a$
in the host, since $a,d,x,y$ would form a K₄. Consequently $dy$ is
opposite too, since all current hits were in $X$. If $y\in\bar R$ then
$x\in V_0$. Otherwise $y\in\bar X$ and $y\in Z$, so $y\in Y_0$.
This uses the witness of [Split §3](../../Alternating/Split.md) and
does not transfer an independent set between signs.

Since $Y_0$ misses $V_0$ and is independent, $Y_0-N(V_0)$ is an
independent subset of $Q$. Therefore
$$
 |Y_0|\le k+\Delta l=h,\qquad
 |Z|\le |Q|+|N[V_0]|+|N(Y_0)|\le z .
$$
Every point of $\bar X-Y_0$ must belong to $A-D$, since it misses
$A'$ and $D$. Exchanging the roles of the shores in §2 bounds $|A-D|$
by $k$. Thus every shared class has size at most $h+k$ by varying
the sign and links. Each link row is one shared class plus at most
$k$ private points. Adding $|A|+|A'|$ to the bound for $|Z|$ proves
the theorem.

## 4. Eight triangles through one point

Let $G_P=J\cup\bar J$ on $P$ and let
$$
 j=2\left(1+2\Delta+2\Delta(2\Delta-1)+2\Delta(2\Delta-1)^2\right).
$$
For the fixed order call a label $u$ exceptional here if there are
$x\in X,y\in\bar X$ with
$$
 ux,uy\in J,\qquad xy\in\bar J.
$$
These are genuine triangles. All three edges are marked. In particular
the sign of $xy$ is different from that of both edges at $u$.

**Adaptive choice.** Three nonexceptional points in $Z-N[V_0]$ mutually
at distance at least four in $G_P$ suffice, using $V_0$ of §3. Denote
their set by $S$ and use in §2 the new cover
$$
 V_1=D-N(S),\qquad
 Y_1=\bar X\cap N_{\bar J}(D\cap N(S)).
$$
Indeed the removed contacts all lie in $X-V_0$. Every displayed
$y\in Y_1$ misses $A$ by the K₄ argument at its neighbour $x\in X$,
and misses $A'$ by its opposite spoke. The cover proof of §3 applies
to any top missing $V_1$, since a witness in $\bar R$ would put the
removed $x$ in $V_0$. The set $S$ misses $D$ since $R\subseteq V_0$
and $S\subseteq Z$. No point of $Y_1$ sees any centre in $J$.
Otherwise $u x y v$ joins two centres in the union graph in at most
three steps if $u\ne v$, and gives the excluded triangle if $u=v$.
Here $ux$ is the edge that caused the removal. Hence $S$ lies in
the new $Q$, as required.

**Simultaneous consequence.** Apart from at most
$$
 4(h+3k)+8\bigl((1+\Delta)l+j\bigr)
$$
labels, every point of $P$ in an all-eight failure must be exceptional
for **all eight orders**. Discard the four shared classes at cost at
most $4(h+k)$ and the eight private parts at cost at most $8k$.
This removes all link contacts, so the remaining labels are in every
$Z$. For each order remove $N[V_0]$ and the nonexceptional labels
remaining in that order. The latter are covered by two radius-three
balls in $G_P$ by the adaptive choice. Their total size is at most $j$.
The union bound gives the formula.

The eight triangles through such a point are distinct. The two shared
classes on a sign are disjoint by retained-edge disjointness. Across
signs any two missing pairs share a link, so membership in both
classes would give both signs to one marked spoke. Thus an edge
between shared classes identifies the two classes and their unique
common link $d$. Its own sign determines which is the current order.
This also proves that a family with no such eight-triangle pattern and
$\Delta=o(|P|^{1/4})$ eventually has a repair. No restriction on
degrees in the six-vertex boundary was used.

## 5. A separate escape by replacing contested contacts

Here is a high-degree alternative. Take $q\in D'-A'$ and start with
the pivot of [16 §§1–2](https://github.com/Drefetr/open-math-agents/blob/e1f3fba8e3c91aa84a618134f9ce1eb226429aa3/RamseyRelative/Parallel/16-edge/Pivot.md)
$$
 Y=D'-A',\qquad U=N(q),\qquad W=\{q\}\cup(A'-N(q)).
$$
Then $q\in Z$, $Y\cup W$ contains $D'$, and $K$ contains $A'$ and
$N[q]$. All rows are independent. $Y\cup U$ contains $N[q]$.
A near missed by $K$ and one anchor gains $q$ off that anchor. A
lower in $Z$ missed by $K$ gains $q$ off both. A near missing $Y\cup K$
gains $q$ to a top missing $A'$. Thus the tests avoiding $v$ pass.

Take independent $V,T$ with $V$ off $A'$ hitting every top and
$A\cup V\cup T$ hitting all nears. This includes $D,E$ and $D,A'$.
Set $B=V\cup T$ and suppose $q\notin B$. For each contested point
$c\in B\cap(Y\cup K)$ suppose a replacement
$c^*\in P-B$ exists with
$$
 N(c^*)\subseteq N(c),\qquad
 c^*\in L\ \Longrightarrow\ c\in L\quad(L=A,A'),\qquad
 c\in N(q)\ \Longrightarrow\ c^*\in N(q).
$$
Require also $c^*\ne q$ for $c\in A'$. Replace $c$ throughout $Y,U,W$ by
$c^*$, allowing shared replacements.
Keep the anchors, $V,T$ and all uncontested memberships.

**Proof.** Neighbourhood inclusion preserves independence, also for
two simultaneous replacements since an edge between replacements
would give an edge between originals by applying the inclusions twice.
The new $Y$ avoids the anchors and the three changed rows avoid $B$.
This accounts for all edges. A trace containing $c$ can gain $c^*$
if it omits it, since $N(c^*)\subseteq N(c)$. Therefore every top,
every near avoiding either anchor and every lower in $Z$ retains each
needed hit. The extension would be in the same allowed domain and
would exceed its bound. The $v$ tests hold by choice.

It remains to check $yuw$ on arbitrary nears. Suppose a near $I$ misses
the three changed rows. If $I$ misses $N(q)$ it gains $q$ to a top,
since $q$ survived in $W$. This top hits $A'$ outside $N(q)$ at a point
of $I$ removed from $W$. Its replacement can also be added, since it
is distinct from $q$ and misses $N(q)$ by neighbourhood inclusion.
Otherwise a point of $I\cap N(q)$ was removed from $U$. Add its
replacement in $N(q)$ to obtain a top. This top must meet the original
$Y\cup W$, disjoint from $N(q)$, at a point of $I$ removed there.
That point's replacement lies outside $N(q)$ and can be added to this
top too. Both cases contradict the top bound.

**Two copies suffice.** Partition the exterior into classes of equal
open neighbourhood and equal anchor memberships. If each class meeting
$D\cup E$ has at least two elements, choose one representative per
such class, avoiding $q$. Use it for $V$ if the class meets $D$ and
for $T$ if it meets $E$, possibly both. These rows are independent
and $V$ avoids $A'$. Tops and nears off $A$ contain all members of
any class they touch, by the same extension argument. Thus $V,T$
pay their tests. Each contested representative has a spare in its
class. A spare equal to $q$ is legal here because the contested
point then lies outside both anchors and outside $N(q)$.

Under the four independent blockages, 16 Pivot §2 supplies a sign for
each opposite link where its row has a point outside this shore, so
one can orient it as $D'$ and choose $q$. This is why the two-copy
condition on every order suffices under the focus hypotheses.

For a genuine example, replace each exterior label of an all-terminal
focus host by two independent copies, lifting every edge completely
with its old marking and sign. Triangles and K₄s project injectively
on their vertices, and every old triangle lifts, so markings and
splitting are exact. A safe set projects to a safe set, with at most
$b$ exterior labels by adjoining the root to that exterior part. Its
size upstairs is at most $C+b=2b+1$, attained by doubling a top and
including the root. New tops are exactly doubled old tops. Outside
bipartite hits lift, and an independent outside hit would project to
one. No hypothesis on multiplicities of the boundary vertices is
needed.

## 6. Finite replay

The code uses standard-library Python. The proofs of §§2–5 and the new
[triangle family](Triangles.md) are paper arguments. There is no new
Lean result or solver assumption.

**Existing genuine control.** Use the all-terminal
[21 pair seed](https://github.com/Drefetr/open-math-agents/blob/50414e359ec3c5f801335f228e443a14757b42da/RamseyRelative/Parallel/21-search/inputs/pair.json)
at its pinned bytes. The new [checker](check.py) imports no search or
host code from earlier reports. It verifies the triangle marking, K₄
test, splitting and boundary on the ambient graph. The full safe cap
is 50. A top plus the root gives the lower witness. For the upper bound,
[cap_tree.py](cap_tree.py) generates a replayable preorder proof against
size 51. A label byte splits on inclusion followed by exclusion.
Byte 255 closes a leaf by a matching in the current forbidden pairs,
greedily taking the least unused label and least available mate.
Each edge costs one unused label. The checker reconstructs conflicts
from bare pairs and triangles with a selected third vertex. It checks
both children, the bound at every leaf and exact exhaustion of the
stream. The 135,545-byte proof regenerates in scratch with SHA-256
recorded in [Checks.txt](Checks.txt).

The checker enumerates ranks independently on each sign by
include/exclude with matching bounds. Every exterior set at the
requested sizes is recorded at its last inclusion. The edge 157,158
hits all tops and both singleton projections occur on every shore,
certifying the two outside claims. On sign 0, first anchor 3 and
second 2, take
$$
 L=[87,94]\cup\{158\},\qquad M=[95,102]\cup\{157\}.
$$
The two nears $A'\cup L,A'\cup M$ miss $A$ and the two projections
are complete to one another. With $T$ empty, $xvt$ forces $V$ to hit
both projections since $zv$ forbids $A'$. This is impossible regardless
of $Y$. These are 21's two negative witnesses. Its positive rows
$Y=\varnothing,U=\{6,51\},V=\{11,53,157\},W=\{6,28\},T=\{60\}$
pass here too. This separates permissions on one order only.

The table in Checks gives explicit $(q,s,t)$ for §2 with
$Y_0=D-A,V_0=D\cap A$ on **all eight orders**. The two additional
triples marked `cross` use the cover of §3. `None` means no additional
witness supplied. Every result is checked by regenerating all 29
independent masks and testing actual ranks. For unchanged-side
extension the neighbourhoods from 21 are $\{1,6,7\}$ on sign 0 and
$\{1,14,41\}$ on sign 1. The checker reconstructs all 46 and 52
old maximum sets by boundary subsets and tests the hits.

For the doubled exterior of §5, take the first copy of the indicated
pivot and second copies of $D,E$ as $V,T$. A contested second copy
is replaced by its first copy. The checker verifies all eight edited
assignments at cap 99. For any site mask the residual capacity of a
projected independent set is the number of unblocked copies of its
labels. The smallest forbidden exterior size is 96, so only projections
of size at least 48 matter. All are in the original rank lists.

**New control.** [triangles.py](triangles.py) generates the family and
checks every ambient marking, split triangle, common-neighbour K₄ test,
exterior connectivity, top participation, joint witness tops, special
triangles and the sufficient reserve counts for the displayed site
assignments. The full safe cap, arbitrary matching choices and rank
bounds in this family are proved in [Triangles.md](Triangles.md).
The local checks do not enumerate all large sets in these graphs.

**Commands.** From the repository root with Python 3.12.16 and the
pinned object available, use a fresh temporary directory.

~~~sh
set -eu
here=RamseyRelative/Parallel/26-resistance
tmp=$(mktemp -d)
pin=50414e359ec3c5f801335f228e443a14757b42da
git show "$pin:RamseyRelative/Parallel/21-search/inputs/pair.json" > "$tmp/pair.json"
python3 -B "$here/cap_tree.py" "$tmp/pair.json" "$tmp/tree"
python3 -B "$here/check.py" "$tmp/pair.json" "$tmp/tree" > "$tmp/run"
python3 -B "$here/triangles.py" >> "$tmp/run"
diff -u "$here/Checks.txt" "$tmp/run"
python3 -B "$here/triangles.py" 4 "$tmp/host.json"
~~~

The last command exports the 688-label example in the 21 host schema.
The triangle family runs without any earlier Git objects. If needed,
fetch the pinned 21 object by SHA or use the raw bytes of the linked
input. The checker pins its SHA-256.

## 7. Provenance

The refreshed source `research/rr-24-synthesis` at
[11e151991283a453d6fa95bc38288f297f328b7a](https://github.com/Drefetr/open-math-agents/commit/11e151991283a453d6fa95bc38288f297f328b7a)
was identical to the reference. The target `research/rr-26-resistance`
was absent and created at that base. Git transport failed certificate
validation. The GitHub connector supplied the isolated sparse snapshot
and the separate pinned reports. The requested 15, 16 and 21 files
matched their Git blob IDs in [Sources.json](../24-synthesis/Sources.json).
The diff is confined to this directory.
