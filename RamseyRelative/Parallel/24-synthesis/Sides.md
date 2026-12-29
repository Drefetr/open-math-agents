# Two exterior contacts and pentagons through the bare neighbour

**A degree-three comparison.** On one sign suppose the bare neighbour
$p$ has exterior contacts $e,f$ and no others. If deleting a single
link vertex destroys every pentagon through $e,p,f$, there is a
triangle-free graph of order $N+1$ at cap $C$. This includes the
case when no such pentagon exists. No saturation, outside
transversals, criticality or hypothesis on the other sign is needed.

In fact $e,f$ can be *any* independent two-point transversal of the
mixed nears on one sign. This extends the common-point comparison of
18 §1. The proof uses the class 6 attachment of 17 §2 and a different
use of the four-cycle from 18. It allows changes to the exterior.
The general case of two contacts remains open here.

## 1. The data on one sign

In the alternating-root setting keep the bare edges and one sign of
the marked edges. The six sites are the root $r$, its bare neighbour
$p$ and the two shores $a,a'$ and $c,c'$. The retained link edges are
$ac',a'c$. Write $J$ for the induced exterior on the remaining $P$,
$M$ for this side minus $r,p$, and $A,A',D,D'$ for the rows in $P$
of the four links in that order. Put $N=|P|+6$, $b=C-1$.

Use the [Split](../../Alternating/Split.md) tests. The side is
triangle-free, $\alpha(J)\le b$, each row hits all independent
$b$-sets of $J$ (tops), and each shore union hits all independent
$(b-1)$-sets (nears). These follow by safely inserting the root
and respectively zero, one or both members of a shore. Matched rows
are disjoint. Hence $\alpha(M)\le C$, and every independent $C$-set
of $M$ consists of $a,c$ or $a',c'$ with a near missing their two
rows. Call these the mixed nears. The matching permits at most two
links and the other choices are excluded by the hit tests.

Let $E=\{e,f\}\subseteq P$ be independent in $J$ and hit all mixed
nears. The actual exterior row of $p$ works when it has size two,
since otherwise $p$ could be added to a $C$-set of $M$. Put
$$
 K=M-E,\qquad B=(N_M(e)\cup N_M(f))\cap V(K).
$$
Then $|K|=N-4$ and $\alpha(K)\le b$. The hypothesis for a general
two-point transversal is that **$B-\{a\}$ is independent in $K$**
for some link $a$, relabelling shores and indices as necessary.
For the actual two contacts, the edges in $K[B]$ correspond exactly
to pentagons $p,e,u,v,f,p$. Indeed neither open neighbourhood
contains an edge, and the intermediate vertices cannot be $r$.
The hypothesis includes stars of arbitrary size centred at a link.

## 2. Single hits in the smaller graph

Every independent $b$-set $I$ of $K$ meets $B$, since otherwise
$I+e+f$ breaks the cap of $M$. More precisely,
$$
 I\cap B=\{t\}
 \quad\Longrightarrow\quad
 t\in P,\qquad
 t\notin (A\cap A')\cup(D\cap D').
$$
Indeed $(I-\{t\})\cup E$ is an independent $C$-set in $M$. Thus
$I-\{t\}$ already contains a mixed pair. The matching forbids
a third link in $I$, and an exterior point in either overlap
would see a member of this pair.

Write $T=B-\{a\}$. It still hits all independent $b$-sets in $K$.
Adjoin $z$ to $K$ with row $T$, making a triangle-free graph $L$
of order $N-3$ and cap $b$. For every $x\in T\cap A\cap A'$
one can even erase $zx$ at this cap. Indeed an $I$ meeting $T$
only in $x$ cannot contain $a$, as $ax$ is an edge. It would
therefore have the forbidden single hit $x$ in $B$.

Recall the four-cycle construction. If $u,v$ have disjoint closed
neighbourhoods in a triangle-free graph of order $N-3$ and cap $b$,
add a cycle of length four with successive rows
$$
 \{u\},\quad \{v\},\quad N(u),\quad N(v).
$$
Each row is independent and consecutive rows are disjoint. An
opposite pair excludes a closed neighbourhood and so leaves at most
$b-1$ old vertices by maximality. This gives the required order
and cap. After erasing $zx$ the pair $z,x$ qualifies, since the
ends of an edge in a triangle-free graph have no common neighbour.

## 3. Closing the cases

If $A\cap A'=\varnothing$, use $a,a'$ in $L$ for the four-cycle.
Their matching partners differ and $z$ misses $a$. If the overlap
contains a point of $T$, §2 already pays. Otherwise choose
$x\in A\cap A'$. It is off both $D$ rows by matching disjointness.
Also $N_J(x)\cap E=\varnothing$, by independence of $E$ when
$x\in E$ and by $x\notin B$ otherwise.

Here the class 6 graph preserves $J$. Use edges and rows in order
$0,\ldots,6$ given by
$$
 01,02,03,14,25,36,45,46,
 \qquad (N_J(x),\ E-\{x\},\ A,\ A',\ \{x\},\ D',\ D).
$$
All rows are independent and disjoint along edges. In particular
$N_J(x)$ misses both $A$ rows. The site graph is triangle-free.
Every independent pair uses an original top row except $04$, which
uses a closed neighbourhood. Its independent triples are
$056,123,126,135,156,234$ and none extends to four. All use a
shore pair except $126,135$, where the mixed near condition applies
because no mixed near contains $x$. These checks give cap $b+1$
and order $|P|+7$. In particular the case $x\in E$ works even
without the pentagon hypothesis.

## 4. Consequences and scope of the audit

For an actual two-contact row, unrestricted comparison failure
therefore forces a pentagon through $e,p,f$ **avoiding each prescribed
link** on that sign. This strengthens the general degree-three test
in [Structural](../../DegreeThree/Structural.md), which only forces
two of the three neighbour pairs to lie on pentagons. The pentagon
here may depend on the prescribed link. The condition is distinct
from 18 §3, where the cycle goes through a retained matching edge
and the obstruction concerns extending an unchanged side.

If $p$ has at most two exterior neighbours in the terminal host,
one side has at most one unless both contacts are bare. In the
first case 18 §1 applies, or the empty-row repair in 17 §4.
In the two-bare case a failure of comparison needs the preceding
pentagons on **both** signs and the selector obstructions of 17 §3
with at least two distinct charges. Neither contact can be omitted
as a transversal on either sign by 18 §1. These conditions use
the same labels but separate trace lists. They do not imply
simultaneous blockage or exclude it.

The two source arguments have different conclusions. In 17 the
class 6 support need only hit tops by its union. Its two parts must
avoid their respective shores, and the middle row must avoid both
parts. In 18 the disjoint-pair branch after removing a common
point only preserves the remaining exterior. Keeping that point's
old edges is not justified. The common-neighbour subtraction in
the other branch is needed for independence of the augmented row.
I found no gap in these comparisons. The calculation in 17's
example exhibits blocked contacts alongside successful packings. This
note is a paper proof of a one-step gain only.
