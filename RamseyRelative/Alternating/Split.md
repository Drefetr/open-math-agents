# A two-rank repair using both colours of the exterior

The construction keeps a chosen exterior fixed and changes its boundary.
It can change edges besides those at the old root. It uses no assumption
on a consecutive Ramsey difference.

## Data on one common set

Write $W=R\cup B$ for the four link vertices below. Let $F$ be the old signed set of order $N$ in a K₄-free graph $G$ of
safe cap $C=b+1$, with $C\ge4$. Keep ambient bare edges on both sides
and use a good signing of the ambient marked edges in $F$. In $F$,
$v$ has a single bare neighbour $p$ and precisely four more neighbours,
all marked. Their link is a four-cycle with shores
$R=\{r_0,r_1\}$ and $B=\{s_0,s_1\}$. The edges $r_i s_i$ are blue
and the others red. The sides can be interchanged and their spokes
at $v$ reversed. No vertex of the link sees $p$, by bareness of $vp$.

Work on
$$
             P=F\setminus(\{v,p\}\cup R\cup B),\qquad |P|=N-6 .
$$
For a chosen sign let $H$ be its side, $J=H[P]$, and
$A_w=N_H(w)\cap P$. Denote the other side by $\bar H$.
The two lists of independent sets of sizes $b$ and $b-1$ use the
**same labels** in $P$. No independence transfer between signs is
assumed. Maximum and near-maximum tests mean the indicated sizes,
even if a list is empty.

Since $v$ extends each independent set of $J$, we have $\alpha(J)\le b$.
The following two tests hold for every link vertex $w$ and the other
vertex $w'$ of its shore.

* Every independent $b$-set in $J$ meets $A_w$.
* Every independent $(b-1)$-set there avoiding $A_{w'}$ meets $A_w$.

Indeed otherwise adjoin $v,w$ or $v,w,w'$ safely. The spokes are
marked, the shore is host-independent, and $v$ has no contact to $P$.
These facts hold even if $vw$ is not in $H$. All $A_w$ are independent,
and rows at endpoints of a retained matching edge are disjoint.

## 1. Two competing completions

Fix an edge $ac$ of the link **absent** from $H$, so $a,c$ are in
different shores. Write $a',c'$ for their same-shore companions.
The retained matching uses $ac',ca'$. Let
$$
                              K_{ac}=A_a\cap A_c .
$$

**First repair.** Suppose there is no independent $(b-1)$-set in
$P$ avoiding $A_a\cup A_c$. Add $a,c$ to $J$ with their original
rows and no edge between them. The resulting graph has cap $b$.
A set using one endpoint misses a transversal at size $b$. One using
both misses a transversal at size $b-1$ as well.

**Second repair.** Suppose instead that we can retain disjoint
subsets $L_a\subseteq A_a,L_c\subseteq A_c$, each passing the two
tests above with its own **unmodified** companion row. Add $a,c$
with these rows and now **join** them. The core is triangle-free
by disjointness. Its independence is at most $b$ since at most one
new vertex can be used and both rows hit the top sets.

In either case call the resulting order-$(N-4)$ graph $T$. It has
two distinct independent transversals of its independent $b$-sets,
$$
                     A_{a'}\cup\{c\},\qquad A_{c'}\cup\{a\}.
$$
The first is independent since $A_{a'}\cap A_c=\varnothing$.
A $b$-set avoiding it omits $c$. If it also omits $a$, it misses
a top transversal in $P$. If it uses $a$, its remaining $b-1$
members avoid both the companion and the retained row at $a$.
The second proof interchanges the shores. The two transversals
differ on the new endpoints regardless of their exterior parts.

The [five-vertex construction](../DegreeThree/Transversals.md)
on $T$ now produces a triangle-free graph on $|P|+7=N+1$ vertices
at cap $C$. Both repairs are conditional implications on the
actual rows, valid without assuming an extremal input.

**Consequence.** A failure of all repairs needs, on *each* sign
and for *each* missing pair $ac$,
$$
         \alpha(J-(A_a\cup A_c))=b-1,\qquad K_{ac}\ne\varnothing .
$$
The first equality is necessary by the first repair, and the upper
bound follows from the top test. Empty intersection gives the second
repair without trimming. Thus the four near witnesses must occur
on the two complementary matchings. No equality for a retained
pair is asserted. Every such near witness $I$ meets $A_p$, since
otherwise $I\cup\{p,a,c\}$ is independent in $H$ of size $C+1$.
It also meets $A_{a'}$ and $A_{c'}$ by the same-shore tests.

## 2. Exact partition criterion

Restore all exclusive contacts to each retained row. This only helps
the two tests, and any unused shared contacts can be assigned either
way. Thus the sole new variable in the second repair is a subset
$X\subseteq K_{ac}$ retained at $a$, leaving its complement at $c$.

For $w=a,c$ call a trace $I$ **eligible** at $w$ if it is independent
in $J$ and either has size $b$ or has size $b-1$ and misses $A_{w'}$.
Discard eligible traces meeting $A_w\setminus K_{ac}$. From each
remaining trace take the nonempty demand $I\cap K_{ac}$. Let
$\mathcal D_a,\mathcal D_c$ be the two resulting families, deleting
duplicates and nonminimal supersets if desired. The exact criterion
is
$$
 X\cap D\ne\varnothing\quad(D\in\mathcal D_a),\qquad
 D\setminus X\ne\varnothing\quad(D\in\mathcal D_c).       \tag{1}
$$
This is just the two row tests after restoring the exclusive parts.
In particular a singleton intersection can fail only if its point
is individually required on both sides. For larger intersections
the obstruction can be collective. One sufficient check is
$$
          \sum_{D\in\mathcal D_a} t^{|D|}
          +\sum_{D\in\mathcal D_c}(1-t)^{|D|}<1
                        \quad(0\le t\le1).
$$
Assign each point independently to $c$ with probability $t$ and
use the union bound. This check is optional. The exact finite
criterion (1) does not involve probabilities.

## 3. Where the two signs must differ

**Every trace giving a demand is absent from the opposite independent-set
list of that size.** More precisely it contains an edge $xy$ in
$\bar H[P]$ with
$$
 x\in I\cap K_{ac},\qquad wy,xy\text{ both of the opposite colour},
 \qquad y\notin N_G(u),
                                                         \tag{2}
$$
where $w$ is the demanding endpoint and $u$ the other endpoint of
$ac$.

To prove this, try to adjoin $v,w$ to $I$ for a top demand, or
$v,w,w'$ for a near demand. The part without $w$ is safe. Every
contact of $w$ into $I$ in the chosen side lies in $K_{ac}$ and
is marked via the triangle $acx$. There is no bare violation and
no triangle through $v$ or through both shore mates. The cap
therefore requires a triangle $wxy$ with $x,y\in I$. The edge
$xy$ must have the opposite colour. The triangle must have a
chosen-colour edge, say $wx$, giving $x\in K_{ac}$. The other
vertex $y$ cannot see $u$, because $w,u,x,y$ would induce a K₄.
In particular $wy$ cannot be in the chosen row. This proves (2).

This allows a direct coupled sufficient test. For any one missing
pair, if at either endpoint every eligible trace that is independent
only on this sign already hits the exclusive part of the row, the
entire shared part can be assigned to the other endpoint. Thus the
second repair works. In particular it works if the two exterior
trace lists agree at both sizes, or if the lists in one sign are
contained in the corresponding lists in the other. Agreement of
the two ranks by itself gives no such conclusion.

**More local certificate of failure.** For each demand, shrink
its set to the points $x$ actually admitting a witness $y$ in
(2) in the generating trace. This is a sufficient-test strengthening,
not an equivalence. If (1) is unsatisfiable, so is the strengthened
system. Repeatedly remove a variable occurring on just one side
and the clauses it satisfies when assigned to that side. Any
solution to what remains extends back, so an unsatisfiable system
leaves a nonempty collection with each surviving variable used by
both endpoints. Thus some $x\in K_{ac}$ has two distinct witnesses
$y_a,y_c$ in $P$. They need not come from the same trace. We have
an opposite-colour two-edge path $y_a,x,y_c$ in $P$, with
$y_a$ seeing $a$ but not $c$ and $y_c$ seeing $c$ but not $a$.
Each of its edges occurs inside a top or near trace that is lost
on passing to the other sign. It is not necessary for the whole
path to lie in one trace.

The four $K_{ac}$, one for every cross pair using its missing sign,
are **pairwise disjoint**. Within a sign, membership in two would
give a common chosen neighbour of a retained matching edge. Between
signs the pairs share a link endpoint and the incident edge to
the supposed common point is marked, so it cannot occur in both
colours. Consequently a failure requires four different centres
of these paths on the same $P$, two in each sign. In particular
each exterior sign must contain at least three distinct edges
witnessed in opposite-sign traces. Two different centres of
degree at least two cannot be supported on just two edges.

The path test is a necessary consequence of failure of the second
repair. It is not a proof that a compatible partition exists.
Neither the two-colour demands nor the equality of all four near
ranks settles arbitrary extensions with the rest of $H-v$ fixed.

## 4. Adding exterior edges without losing a row

The preceding witness can be strengthened. A repair still follows if
for some missing pair every $x\in K_{ac}$ has an endpoint $w=w(x)$
such that **no** witness $y$ in (2) for that endpoint has a common
neighbour with $x$ in $J$. Choose this endpoint to lose $x$, and
assign $x$ to the other endpoint. For every such witness at $w(x)$
add the edge $xy$ to $J$.

These additions are simultaneously legal. Each $y$ lies outside
$K_{ac}$ and the centres form an independent set. A triangle
using one added edge is excluded by the common-neighbour test.
Two added edges with a shared outer endpoint cannot form a
triangle since their centres are independent. For a shared centre
$x$, both outer endpoints belong to the host common neighbourhood
of $w(x),x$, which is independent by K₄-freeness. The added edges
are bipartite so cannot make a triangle by themselves either.

All four original rows stay independent. An added edge has one
endpoint $x$ lying in the two endpoint rows and neither companion
row. The other endpoint $y$ lies in neither endpoint row by (2).
No new trace is created. Any surviving eligible trace failing
a retained row was an old demand there, so would contain a witness
edge $xy$ at a centre lost by that endpoint. That edge was added,
a contradiction. Apply the second repair to the enlarged exterior.

Thus in a failure each missing pair has a centre $x$ with witnesses
$y_a,y_c$ as in §3 and **both** edges $xy_a,xy_c$ have a common
neighbour of their ends in $J$, possibly the same one. Each such
neighbour $z$ gives a triangle $xyz$ with two chosen-colour edges
and the opposite-colour edge $xy$. It cannot see the corresponding
$w$ in the host by K₄-freeness. In particular each sign needs at
least two centres of this type on the same labelled exterior.
[Explicit examples](Demands.md) show that these triangles can
actually occur at all four pairs.

## 5. Finite control

[split.py](split.py) enumerates labelled triangle-free exteriors
of orders three through five with independence number $b\ge3$,
using that number as the cap. Choose all ordered quadruples of
independent top transversals $A,Y,C,Z$ passing the two companion
tests and the disjointness requirements $A\cap Z=C\cap Y=\varnothing$.
These are abstract row inputs. No ambient realisability is assumed.
For each, compare (1) with all disjoint subrow choices. For each
exterior the script also constructs and checks the actual order
$|P|+7$ graph for the first example of each applicable type
(first test, empty intersection, overlapping rows allowing an
extreme partition, overlapping rows requiring a proper split).
It uses the earlier four-cycle construction after adding the
first completion.

| Order | Exteriors | Tuples | First test | Split | Split with overlap | Only proper splits | No split |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 3 | 1 | 96 | 69 | 51 | 27 | 3 | 45 |
| 4 | 23 | 4,652 | 2,656 | 2,584 | 1,450 | 154 | 2,068 |
| 5 | 376 | 313,750 | 255,795 | 239,435 | 135,975 | 13,645 | 74,315 |

The first and split tests overlap. A proper split assigns a nonempty
part of the intersection to each endpoint.
