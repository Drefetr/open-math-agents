# A lower-trace obstruction using the ambient contacts

**Theorem.** Count the marked link-to-exterior incidences on the
terminal labels, counting a point incident with several links once
per such link. Under the four independent-outside blockages there
are at least 18. At equality let the two links with four incidences
each be the anchors. They form a shore. Write $c,c'$ for the other
two links. Let $R$ be the exterior minus the **entire ambient**
neighbourhoods of both anchors. For a boundary vertex $w$ let $F_w$
denote its bare exterior contacts.

On either sign there is a choice passing **all tests except possibly
the lower one**, for both orders. Failure of the unrestricted edit
on both signs therefore forces on **each** sign a lower trace in $R$
blocking at least two of the following three insertions.

* To block $c$ it must meet $F_c$.
* To block $c'$ it must meet $F_{c'}$.
* To block $p$ it must meet $F_p$ or contain both endpoints of
  an ambient edge between exterior neighbours of $p$.

A single point can block two insertions. The lower trace on one sign
need not be independent on the other. In particular either of these
conditions suffices at equality for the full edit.

1. Both $F_c$ and $F_{c'}$ are empty, with arbitrary contacts at $p$.
2. The signed row at $p$ is empty on one sign, and on that sign
   no independent lower in $R$ hits both bare sets. For example it
   suffices that the sets are disjoint and completely joined in $J$.

The argument does not need saturation or the outside bipartite sets.
It does not settle arbitrary bare contacts at 18. It is a fixed-anchor
application of the contact classification of
[14 §§1–2](https://github.com/Drefetr/open-math-agents/blob/6bd3994f5518cca5f34205db44e5f6a140adb749/RamseyRelative/Parallel/14-fourrows/Contacts.md).
The free choice of all seven rows there is a different problem.

## 1. A sufficient condition with no contact count

Fix one sign $s$. A local cover of a link $w$ consists of $F_w$ and
a selection of its marked exterior contacts containing no edge of
sign $s$ and meeting every edge of the other sign between those
contacts. All edges between contacts are marked through $w$, and
no bare contact sees another contact. A cover is independent in $J$.
If an independent trace misses the cover, inserting $w$ into it is
ambient-safe. A bare conflict is excluded and a triangle would need
an edge of the other sign missed by the cover. By adjoining the root,
each cover hits every top. Covers at two different members of one
shore jointly hit all nears by the same argument. In particular the
original signed rows are covers.

Fix anchors $a,a'$ in that order, with original rows $A,A'$. Take
$U,W$ to be covers at $a,a'$ respectively. Write $K=U\cup W$.
Take $V,T$ to be covers at $c,c'$ respectively. It is enough that
$$
 K\cap(V\cup T)=\varnothing,\qquad V\cap A'=\varnothing,\qquad
 \alpha(J[P-(A\cup A'\cup K)])<m.
$$
Use $Y=\varnothing$. The triangle tests hold, every pair has
a cover, every triple contains $xz$, $uw$ or $vt$, and the last
inequality is exactly the four-set test. Thus without that inequality
only the lower test remains. In particular the $xvt$ test uses the
**two** covers $V,T$ and allows $V$ to meet $A$.

Suppose additionally that $A\cup A'\cup K$ contains all exterior
contacts of the anchors, so its complement is $R$. Any missed lower
$I$ can take both anchors safely. If at least two of $p,c,c'$ can
individually be inserted into $I$, they can be inserted together
with both anchors. Indeed $p$ misses the links, $c,c'$ are
nonadjacent, all anchor-to-opposite link edges are marked, and
no point of $I$ sees either anchor. The resulting safe set has
$m+4=C+1$ points, impossible. Hence at least two insertions are
blocked. For any of these vertices the exact blockage is a bare
hit or an ambient edge in the trace between its neighbours. This
argument uses only the input host.

## 2. Applying the classification at 18

Here is the finite input and its verification, reproduced independently
in [contacts.py](contacts.py). Index the two opposite links at a link
$w$ by the sign $k=0,1$ on which the respective link edge is missing.
Record each marked contact as $(s,i,j)$ with its colour at $w$ and
its colours at those two links, using $-1$ for absence. A contact
to an opposite link is marked by the triangle. A bare contact at
$w$ cannot see either opposite link. No cover can be entirely
outside the opposite shore's original rows on either sign, by the
independent-outside hypothesis.

* For up to four marked contacts, the unique surviving profile is
  $(0,0,-1),(0,1,-1),(1,-1,0),(1,-1,1)$.
  In particular each group belonging to an incident link edge has
  constant colour here and two different colours there. Adjacent
  links cannot both have four. There are at most two fours, giving
  the lower bound 18, and equality requires $4,4$ versus $5,5$.
* At a five opposite two fours the two groups are disjoint and
  there is one private marked contact. For either sign the group
  at the missing link edge, together with the bare contacts,
  gives a cover.

For verification enumerate sorted multisets of the triples, excluding
monochromatic triangles on link edges. The original sign-$s$ row
must have a common sign-$s$ contact on the missing link edge, since
it cannot be outside and the retained edge forbids a common contact
of that sign. On each pair of marked contacts try no edge and
each colour consistent with splitting the triangle at $w$.
A shared opposite link forbids the edge by K₄-freeness. Exclude
triangles in the ambient neighbourhood. Reject the local pattern
if any subset of the points outside the opposite rows on either
sign forms a cover together with the bares. At a five, require
that the ordered colour pairs on each incident link edge agree
with the four profile read at the other end. The remaining cover
claims are verified by subset enumeration. This allows extra local
patterns, so no realizability assumption enters the proof.

On sign $s$ take the four-links as $a,a'$. Let $c$ be the missing
partner of $a$ and $c'$ the missing partner of $a'$. At each four
use its **retained** group and its bares in $U,W$ respectively.
This is a cover since each group is independent even in the host
by K₄-freeness. The original row uses the other group with the
bares, so $A\cup A'\cup K$ covers the entire ambient anchor
neighbourhood in $P$. At each five use the **missing** group and
the bares in $V,T$ respectively. A common point belongs to just
one link edge by the profiles. The group choices therefore give
$K\cap(V\cup T)=\varnothing$ and $V\cap A'=\varnothing$.
Common bare points within a shore cause no problem. Section 1
applies. The only marked contact of either five that could lie
in $R$ is its one private contact, proving the two bare-hit
requirements. A trace missing the signed row of $p$ cannot block
$p$ by triangle splitting. This proves the stated corollaries.

The four rows $A,A',U,W$ all come from the **same shore**. Missing
these rows leaves $c,c'$ potentially blocked by bare contacts,
even though no common point remains. Merely covering the common
points would not establish the four-set test here.

## 3. Switching to the other anchors

At 18 one can keep $Y,U,W,V,T$ from §2 and instead anchor at
$c,c'$ with their original signed rows, in that order, **provided
$F_c$ misses the original row of $c'$**. Indeed no common point
of $V$ sees $c'$, so this suffices for the only new disjointness
test. Both orders qualify if the two fives have disjoint ambient
exterior rows. The pairs and triples pass as in §1.

Now the four rows at $x,z,u,w$ are covers of the **four different
links**. The only common contacts not covered are two points
$q,q'$, one per missing edge. They are the unique points in those
groups with opposite sign at the five. A missed lower must contain
at least one of them. Otherwise it could take all four links safely,
since each has a missed cover and no common point can make a triangle
with two links. If just one occurs, omit one endpoint of its link
edge. The other three links can be inserted safely. In this case the
lower must also block $p$, or one could add $p$ as well.

Consequently if the signed row of $p$ is empty, failure in this
order requires a lower containing **both** $q,q'$ and missing the
four covers. For example the full edit succeeds if $qq'$ is an
edge of $J$. This second obstruction and that of §2 concern the
same host, but can use different lowers even on a single sign.
