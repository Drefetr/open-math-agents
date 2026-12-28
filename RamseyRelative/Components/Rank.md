# A missing pair reduces the remaining tests to one induced rank

Use the [direct seven sites](../Bipartite/README.md). Fix one sign
with exterior $J$ on $P$, cap $C=b+1$ and original rows $A,A',D,D',E$
at $a,a',c,c',p$, respectively. The cross edges $ac,a'c'$ are absent
and $ac',a'c$ retained. Use $A,A'$ as anchors and write
$Z=P-(A\cup A')$.

## 1. Keep one row of each shore

Take independent $Y,V\subseteq Z$ jointly hitting the tops. Choose
an independent $T$ off $Y$ with $V\cup T$ hitting every top. Consider
only choices with
$$
                  A\subseteq U,\qquad D\subseteq W .
$$
Thus $K=U\cup W$ must avoid $V\cup T$. In particular $V$ must
avoid $D$. These choices pin opposite colours on the old rows,
but allow duplicate isolated vertices. A vertex of $A\cap D$ occurs
in both rows and has to be isolated in $J[K]$.

Put $K_0=A\cup D$. Form the graph $L$ by keeping the induced graph
of the chosen sign on $(P-K_0)\cup\{a'\}$. The extra vertex
$a'$ has precisely row $A'-K_0$. Then $\alpha(L)\le b-1$.
Indeed a top missing $A$ is impossible, and sets using $a'$ miss
both anchors in their exterior part.

**Exact criterion.** For independent rows extending the two seeds and
respecting the site disjointness tests, the seven-site repair succeeds
if and only if
$$
                     \alpha(L-(K-K_0))\le b-2 .                 \tag{1}
$$
Every top already hits each of $U,W$ separately. Hence there is no
further requirement that any active top see both colours when the
other components are flipped. The remaining near tests require $K$
to hit all near sets, since $A\subseteq K$. These are exactly the
rank $b-1$ tests in (1) omitting $a'$. The tests at that rank
using $a'$ are exactly the lower traces in $Z$ missing $K$.

## 2. Two rows supplied by the host

Let $R$ be the common exterior contacts of $a',c$ with **both**
spokes of the opposite sign. Then
$$
                 (E\cup R)-K_0
$$
hits all independent $(b-1)$-sets of $L$. It is bipartite since
$E$ is independent in $J$ and $R$ is host-independent by K₄-freeness.

For a near set missing $K_0$, the contact in $E$ is compulsory.
Otherwise the near set could take $a,c,p$ on the chosen side.
For a lower trace $S\subseteq Z-D$ missing $E$, insert
$p,a,a',c$ into $S$ in the original host. This reaches size $b+2$.
There is no bare violation. No triangle with two members of $S$
is possible since it would be monochromatic, and the inserted four
have no triangle. The only possible triangles use $ac$ or $a'c$
with one member of $S$. Both spokes would be opposite, so only
the retained pair $a'c$ can work, proving $S\cap R\ne\varnothing$.
Thus one prescribed opposite pair suffices, even without knowing
whether the lower trace misses $D'$.

**Component corollary.** If the whole set $K=A\cup D\cup E\cup R$
avoids $V\cup T$, test $J[K]$ for bipartiteness. In each nontrivial
component require the vertices in $A$ to occupy one side and the
vertices in $D$ the other. Equivalently all pins must prescribe
the same flip within that component. Isolates may be duplicated.
If feasible this gives a repair without examining any lower traces.
The same proof permits trimming the added contacts subject to (1).

In particular take $T=A'$ when $A'$ misses this $K$. For a given
bipartite top transversal $B\subseteq Z$, one can arrange $V$ off
$K$ exactly when the points of $B\cap K$ occupy a single colour
class in each component of $J[B]$. Flip each such component to put
them in $Y$. This suffices independently of the component test on
$K$ because the only overlap constraint here is $V\cap K=\varnothing$.
It is a simultaneous criterion using the host and the two
bipartite supports.

## 3. An exchange with no restriction to the outside support

Write $M=K-K_0$. If $\alpha(L)<b-1$, (1) already holds. Otherwise
(1) is equivalent to the existence of a nonempty independent set
$X$ in $L$ with
$$
                \alpha\big(L[N_L[X]-M]\big)<|X|.              \tag{2}
$$
Any independent $(b-1)$-set $I$ in $L$ missing $M$ could replace
$I\cap N_L[X]$ by $X$, a strict gain. Conversely under (1) take
any maximum independent set $X$ of $L$. Its closed neighbourhood
is all of $L$, giving (2). This is an exact dual test, useful
when a small witness pays for a large trace list.

Here $X$ need not be contained in $Y$ or even in $K$. The two
rows may share the task of covering its neighbourhood. For
$X\subseteq Z-D$, (2) simplifies to
$$
                     \alpha(J[N_J[X]-K])<|X|.
$$
In a failure of (1) there is a **single** independent set $I$
in $L-M$ into which every independent $X$ of $L$ can be matched
along adjacency or equality, allowing a different matching per $X$.
Indeed choose a missed $(b-1)$-set. The replacement argument gives
$|I\cap N_L[B]|\ge|B|$ for every $B\subseteq X$. Apply Hall.
Thus even restrictions to a handful of test sets must be consistent
with the same missed trace. This statement concerns a fixed $K$.

### A witness using both points away from the outside support

On labels 0 through 8 take edges $07,13,15,23,26,38,45,57,68$.
Using concatenation for subsets, set $A=124,A'=58,D=4,D'=58,E=04$.
These abstract rows pass the ordinary upper tests. Both tops
$01248,12478$ have only a single point outside the anchor rows,
respectively 0 and 7, which are adjacent. Take $Y=0,V=7,T=A'$.
The residual near set is $0356$, and the residual lower sets are
$036,367$. Use $U=A,W=346$ and $X=36$. The closed neighbourhood of
either point of $X$ has the unpaid point 8, so neither singleton
suffices in (2). Together their only unpaid neighbour is still 8,
and both points lie outside $Y$ and $V$. The script checks the
resulting graph of order 16 at cap six. This illustrates the
exchange on a single anchor orientation without claiming a host
realisation.

## Controls

Run the standard-library script [rank.py](rank.py) from this directory.
It checks (2) for every paid subset of every labelled triangle-free
auxiliary graph on three through five vertices. In failures it
verifies all Hall inequalities on a common independent set.
The signed controls use the order-ten family of
[Support](../Bipartite/Support.md), recomputing ambient marking,
K₄-freeness, triangle splitting and exact safety. On 23,248
directed choices they check 248 residual near traces and 912
residual lower traces, of which 328 require the opposite centre
because they miss $E$. These tests check the rank reduction.
They do not assume simultaneous outside independent blockage in
the small hosts.
