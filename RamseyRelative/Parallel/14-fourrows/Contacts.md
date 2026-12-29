# Using the ambient link to choose free rows

Write $s$ for the chosen sign. At link vertex $a$ let $F_a,M_a$
be its bare and marked ambient contacts in $P$. A **local cover**
at $a$ is $F_a\cup L$ where $L\subseteq M_a$ contains no edge
of sign $s$ and hits every edge of sign $1-s$ inside $M_a$.
Every ambient edge inside $M_a$ is marked through $a$.
No point of $F_a$ sees another contact of $a$ by bareness.
The original row is a local cover by triangle splitting.

## 1. A sufficient condition with no incidence bound

Every local cover is independent in $J$. If a $J$-independent set
$I$ misses it, $I+a$ is ambient-safe. There is no bare conflict,
and a triangle using $a$ needs an opposite-colour edge inside
$I\cap M_a$, which the cover forbids. Thus every cover hits all tops
by adjoining the root as well. Two covers at the two different
vertices of a shore jointly hit all nears by the same insertion.

Call a point of $P$ **common** if it sees links on both shores
in the ambient graph. Choose $X,X'$ as covers at the two links on
one shore and $U,W$ at the two on the other. Choose $Y$ as any
cover on the second shore and $T$ as any cover on the first. These
may be fresh choices. Take $V=\varnothing$. Require
$$
  Y\cap(X\cup X')=T\cap(U\cup W)=Y\cap T=\varnothing.
$$
All pairs and triples pass. Every pair has a cover and each triple
contains $xz$ or $uw$. If the first four rows cover all common
points, the lower test passes too. Indeed a lower $I$ missing those
rows would then allow all four links to be added safely. One link with two
points is safe by its cover, two links with one point require a
common contact, and the link square contains no triangle.
This would give $m+4=C+1$. In general **every missed lower must
use an uncovered common point**.

If there is only one such point $q$, seeing just one vertex on at
least one shore, omit that vertex. The remaining three links can
be added to $I$ safely. Since $p$ sees no link by bareness of $rp$,
$I+p$ must be unsafe, or $p$ and the three links would exceed the
cap. Thus $I$ meets $E=N_H(p)\cap P$ and in fact contains either
a bare contact of $p$ or two points forming a triangle with $p$.
This argument concerns the old ambient graph only.

**Unbounded class.** For instance, suppose each common point sees
exactly one link on each shore. On each link assume there are no
ambient edges between its common and its other exterior contacts.
Orient the square cyclically. At each vertex take its bare contacts,
all common points of its outgoing edge, and the original sign-$s$
row among the remaining noncommon contacts. The two common groups
at a link are individually independent by $K_4$-freeness. Taking
one entire group covers every edge among the common contacts.
These four local covers are disjoint across shores and cover all
common points, so use $Y=U,T=X$. This works at arbitrary sizes and
uses neither outside hypothesis.

## 2. Applying independent outside blockage

Assume henceforth that on neither sign does either shore admit an
independent top transversal outside its two original rows. The
outside bipartite hypothesis is unnecessary here. Put
$h=\sum_a |M_a|$. We use the contact classification of 09, replayed
in [contacts.py](contacts.py). Index the opposite links at $a$ by
$c_0,c_1$ with $ac_i$ of colour $1-i$. Encode a marked point by
its colour at $a$ and its two colours at $c_0,c_1$, using $-1$ for
absence. Such opposite contacts are necessarily marked.

No local cover can avoid the opposite shore's two original rows,
since that would be an independent outside transversal. In particular
the original row has a common point on each sign, of triple type
with colour $s$ at both $a$ and $c_s$. Applying this and the same
exclusion to **all** local covers gives at least four marked contacts
per link, with a unique profile at four,
$$
 (0,0,-1),\quad(0,1,-1),\quad(1,-1,0),\quad(1,-1,1).
$$
On each incident edge the two common contacts have constant colour
at this link and distinct colours at the opposite link. Hence
adjacent links cannot both have four. In particular $h\ge18$.

**Equality gives repair on both signs.** The counts are $4,4$ versus
$5,5$. At each five-link the two common groups each have two
points, and there is one additional private marked contact. In
fact the five-link cannot have a point common to both four-links.
Such a point forbids edges to every other common contact by
$K_4$-freeness. The precise incidence assertion, including exclusion
of that possibility, follows from the five-profile enumeration
below. Every common point thus belongs to a unique edge of the square.

At each four-link take the common group on its **retained** edge.
At each five-link take the group on its **missing** edge. Include
the corresponding bare contacts throughout. These choices cover
each common contact exactly once. At the four-link the other group
is independent. At a five-link denote the retained and missing
groups by $R,M$ and the private point by $e$. On sign $s$ all of
$R$ lie outside the two opposite rows by the four-link profile.
If $e$ has no edge of sign $s$ to $R$, then $R\cup\{e\}$ together
with the bare contacts gives a forbidden outside cover, since $M$
is independent. Nor can $e$ see both points of $R$. Otherwise on
the other sign choose $e$ and the points of $M$ not seeing $e$,
together with the bares. This is outside, and the omitted points
of $M_a$ are all neighbours of $e$ in the triangle-free ambient
neighbourhood of $a$, hence independent. So $e$ has exactly one
edge to $R$, of colour $s$. This proves that $M$ with the bares
is a local cover. The four chosen rows are disjoint across shores.
Use $Y=U,T=X$ in §1.

## 3. Nineteen incidences

**Finite theorem.** For $h=19$ every sign admits the §1 construction
with at most one common point left uncovered. Such a point sees just
one link on at least one shore. Hence if $E$ is empty on either sign,
a free repair exists. For failure, on each sign every one-point
choice must have a lower trace avoiding its four rows, containing
that point and blocking $p$ as in §1.

Moreover after orienting the counts as below, simultaneous failure
requires the following ambient patterns in the marked neighbourhoods.

* At $4,4$ versus $6,5$, the six-link has a cycle of length six
  (possibly with chords) and two private contacts of different spoke
  colours. At least one four-link has a four-cycle with alternating
  edge colours.
* At $4,5$ versus $5,5$, some five-link on the second shore has an
  induced five-cycle. The four common groups are pairwise disjoint
  with sizes $1,2,2,2$ or $2,2,2,2$ in some order.

Here is the finite proof and the coverage argument for the enumeration.

1. At a link, enumerate sorted multisets of triples. Exclude
   monochromatic triangles through a link edge. Enumerate absent
   edges and both possible colours among its contacts, excluding
   monochromatic triangles through this link, edges within a common
   group and triangles in the ambient neighbourhood. Marking through
   labels outside the terminal set is allowed. For a proposed colour
   $t$ on a contact pair, forbid selecting both endpoints on sign $t$
   and selecting neither on sign $1-t$. Intersect the allowed lists
   and reject any profile with an outside cover on either sign.
   The bare contacts never intersect opposite-shore rows. This proves
   the bounds in §2 by exhaustive enumeration through four contacts.
   With two opposite fours, match both lists of ordered spoke colours
   before enumerating at five. The two surviving five-profiles have
   exactly the four common entries prescribed by the fours (one
   contact of each colour at the five-link on each edge), plus one
   private contact of either colour. The missing-group choice is
   checked independently on all their surviving edge patterns.
2. At 19 the displayed count splits exhaust all possibilities by the
   lower bound and the exclusion of adjacent fours. Write the link
   edges as $A_iD_j$ of colour $1\mathbin{\mathrm{xor}}i\mathbin{\mathrm{xor}}j$.
   Use $A_0$ of size four and $D_0$ of size six if present, swapping
   sign names if necessary. Match the two-colour multisets at both
   ends of each edge and try every compatible bijection. The code
   checks that no surviving $A$ profile has a point touching both
   $D$ links. Use the index at its unique $D$ link to name each
   common point. This also identifies a $D$ point shared by the two
   $A$ links. Private contacts may coincide within a shore. They do
   not affect any cross-shore disjointness or common-point coverage.
   Edge lists chosen locally need not be consistent on shared labels.
   Keeping such extra inputs enlarges the domain, and every actual
   host yields an enumerated tuple.
3. Project every local cover to the common labels. All remaining
   disjointness constraints are across shores, so each selected
   projection lifts independently. Enumerate the four row projections
   and test for compatible $Y,T$ from their respective lists.
   The code tests full coverage first, then allows one omitted point
   on **each** sign needing it. Where both full tests fail it checks
   the stated cycles by all cyclic orders and checks the incidence
   conditions directly.

| Counts | Encodings | Full on both | Only sign 0 full | Only sign 1 full | Neither full |
| --- | ---: | ---: | ---: | ---: | ---: |
| $4,4$ vs $6,5$ | 259584 | 257344 | 928 | 928 | 384 |
| $4,5$ vs $5,5$ | 137540 | 117402 | 9999 | 9999 | 140 |

These are local encodings with possible repetitions. The last column
has no implication of realizability or infeasibility of free repair.
[Checks.txt](Checks.txt) records the run. No solver is used.
