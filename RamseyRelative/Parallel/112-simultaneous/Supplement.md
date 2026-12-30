# 112 supplement · A two-point cover cannot occur

This is a paper result in the setting of [README §§1–2](README.md).
It rules out the positive-deficit branch for the hub and one private
candidate when the free row has only one point. This includes guarding
the two path interiors, even with separate witnesses. For the full
shared-witness set it forces an odd cycle through a proposed common
blocker. For several candidates there is a common clique constraint
and a necessary incidence with the $xl$ arm.

**Limitation.** I do not derive a positive deficit. The results below
give lower bounds on the cover size. To finish by contradiction one
still needs an upper bound on that same cover, or a different repair.

## 1. Keeping the two restricted rows fixed

Keep the original graph, minimum rows, $J=\varnothing$ and notation
of the README. Take disjoint independent $S,U\subseteq W$ missing
$N(A),N(Q)$ respectively. Put these additions at 6 and at 12,14.
They remain fixed until explicitly changed. Put
$$
 D_0=D\setminus(A\cup Q\cup S\cup U),\qquad W_0=W\cap D_0 .
$$
Call an exterior selection admissible here if it is intrinsically safe
in $D$, has size $C-3$, lies in $D_0$, contains $p$, hits both $B$
and $H\setminus\{p\}$, and all its selected $B,H$ pairs have a common
neighbour in $D$. For each label keep only the true conflicts of the
README contained in at least one admissible selection. Denote the
result by $\mathcal F_i$. For a fixed $Z\subseteq W_0$ we may
further restrict to admissible selections missing $Z$ **only when
specified**. Different conflicts need not occur together.

For every independent $I\subseteq W_0$ there is an admissible $E$
missing $I$ on which the hub is blocked and
$$
 \tau\left(\bigcup_{t\in L'}\mathcal F_t[E]\right)\ge |L'|
 \qquad (L'\subseteq L).
 \tag{1}
$$
Indeed use $I$ at both 0 and 3 in README §2. These additions never
put $B,H$ together. The two unit costs at $v,w$ give the paid
returns and, by [Reopening §2](../../JointRepair/Reopening.md)
in the first-failure setting, a nonempty $L$. The private labels
are independent tips of $vw$. After hitting their conflicts one
can return all of them together with $x,y,v$. The hub instead uses
$x,y,w$. It is essential that (1) uses the original $v$ quartet,
without charging any $wt$ tips.

Every hub conflict is inside $W_0$. A private $t$ misses $H$ and
its contacts on $B$ are marked via $l$. Thus its only possible
conflicts are bare singletons in $W_0$ and supported pairs in
$W_0\cup B$ meeting $W_0$. A singleton is isolated in the link.
Every pair is tested for support in the original $D$, even after
choosing the two restricted rows.

## 2. Switching from a contact to its link partners

**Lemma.** No two points $b,f\in W_0$ cover $\mathcal F_t$ if
at least one of them, say $f$, has no conflict pair with $B$.
In particular this holds for $f\in N(x)$ since $B$ and $f$ are in
the independent set $R\cap N(x)$.

A cover with at most one point, or with two nonadjacent points, could
itself be $I$ in (1). Otherwise let the points be $b,f$, each needed,
so both see $t$ and $bf$ is an edge. Neither spoke to $t$ is bare.
Use
$$
 I=\{b\}\cup\{r\in W_0:\{f,r\}\in\mathcal F_t\}.
$$
This set lies in $T_{tf}$ and is independent by clique exclusion.
Every conflict not hit by $b$ contains $f$ and is a pair with its
other endpoint in $W_0$ by hypothesis. Hence $I$ covers all the
conflicts, contradicting (1). This argument deliberately leaves $f$
unguarded. $\square$

**Path consequence.** On the paths of README §4 put $s_u$ at 6 if
in $W$, and take $f=s_x$ at 0,3 if in $W$. This is legal since
$s_u$ misses $A$ by the old $u$ row. The two retained contacts are
distinct since $R$ misses $T_{ux}$. An interior in $H$ is irrelevant
to all the conflicts. The same argument allows any other legal
fixed additions to 6 and 12,14 disjoint from the free row.

For the hub and any $t\in L$, the true conflicts in
$D_0\setminus\{f\}$ require **at least two points** to cover.
Indeed an admissible selection avoiding $f$ blocks the hub, so a
one-point cover must be a point $b\in W_0$. If it covers every
surviving true conflict, then $b,f$ cover $\mathcal F_t$, contrary
to the lemma. When $f$ was omitted just guard $b$. Thus even a
matching from $f$ to a tip of $wt$ cannot rescue a positive deficit
in this test. The proof permits every possible incidence of that
tip with the other rows.

Here and below “surviving” means restricting the already defined
families to conflicts disjoint from the free row. It suffices to
cover all such conflicts that occur on admissible selections, **even
ones meeting the free row elsewhere**. Restricting the selections
themselves to those avoiding $f$ before switching rows would not
justify this step.

## 3. What a larger shared-witness set must do

For $z$ witnessing both middle edges, start with
$Z_0=W\cap T_{q_0z}$. This is independent. Take
$S=Z_0\setminus N(A)$, $U=\varnothing$ and $Z=Z_0\setminus S$.
The total deletion is unchanged, and $s_u$ when retained is in $S$.
All points left in $Z$ see $A$ and $q_0$. The following argument
also works for any fixed restricted rows and any independent
$Z\subseteq W_0$.

Suppose $b$ alone hits all surviving hub and $t$ conflicts off $Z$.
By (1) with $I=Z$, $b$ is in $W_0\cap N(a)\cap N(t)$ and occurs
on every such compulsory selection. Consider the graph induced on
the endpoints of $\mathcal F_t$ in $W_0\cup B$, using **all** edges
for independence, including unsupported ones. Its component at $b$
must have an odd cycle or an odd path between two points of $B$.
Otherwise use a bipartition shore of this component missing $B$,
and use the endpoints in $Z$ on the other components. In the
component at $b$ an isolated bare singleton is taken if present,
and a nontrivial component has no bare singleton. This gives a
legal independent cover forbidden by (1). The graph lies in the
triangle-free link of $t$, so cycles have length at least five
and odd paths between points of $B$ have length at least three.

More locally, some $g\in Z\cap N(t)$ must see $b$, since otherwise
$b$ and all endpoints in $Z$ form an independent cover of the
private conflicts. If just one point of $Z$ occurs in the private
conflicts then it must have a conflict pair with $B$ by §2, and
so must $b$ by interchanging the points. In particular if only
$s_x$ occurs this is impossible. Thus a larger shared-witness set
cannot escape the one-interior test merely by including irrelevant
members. It needs a further private conflict at a point of
$W\cap T_{q_0z}\cap N(A)$ other than $s_x$.

## 4. Several private candidates on the two interiors

Return to the fixed restricted rows of §2. Put $Z=\{f\}$ for
$f=s_x\in W_0$. Let $\varnothing\ne L'\subseteq L$, $k=|L'|$.
Suppose the surviving true conflicts of $\{a\}\cup L'$ off $Z$
have a cover $D_*$ of size less than $k+1$. By (1) with $I=Z$,
it has size exactly $k$, every point is needed for the private
conflicts on that same selection, and $D_*\subseteq W_0\cup B$.
The hub needs at least one of its points in $W_0$.

Put $K_*=D_*\cup\{f\}$ and $K_W=K_*\cap W_0$. Then

* $K_W$ is a clique of order two or three. Every member sees some
  private label in $L'$, and at least two members see the hub.
* Every $t\in L'$ has a supported conflict pair meeting $B$.
  If $K_W$ has order two, every $t$ has a conflict **missed by**
  $K_W$ and hence incident with $D_*\cap B$. In particular $k\ge2$.
* For every $c\in K_W$, there is one admissible selection missing
  $c$ and containing all of $K_*\setminus\{c\}$. Thus the $B$
  points of the cover are compulsory together in all these tests.
  Each has the common witnesses with $p$ and every selected member
  of $H$ required in README §2.

Indeed $K_*$ covers the full true families before choosing the
free row. Any two nonadjacent points in $K_W$ could be guarded
together, leaving at most $k-1$ points for the private families
in (1). Clique exclusion gives the upper bound three. Guard just
$c$ and apply (1) again. Every remaining cover point must occur
and must hit some private conflict, proving the third assertion
and the private adjacencies. A sole hub contact in $K_W$ could be
guarded by itself, also impossible.

If some $t$ has no conflict pair meeting $B$, its conflicts are
covered by the members of $K_W$ seeing $t$. At most two see $t$
by clique exclusion, and §2 excludes that cover. If $|K_W|=2$
the same lemma applies even with $B$ contacts because one point
is $f$. In fact $D_*\cap B$ is nonempty even when $|K_W|=3$. Otherwise every private family would be covered by $K_W$. Any one with a conflict containing $f$ would then be covered by at most two points including $f$, impossible by §2. Such a conflict is forced by guarding another clique point. Thus the three-point clique requires $k\ge3$. When $f$ is absent,
(1) already needs $k$ cover points and guarding any one of the
hub's cover points in $W_0$ contradicts that bound.

## 5. Remaining step and verification

For the two interiors a sufficient missing result would be that
for some allowed restricted rows and some $t\in L$ the surviving
true hub and $t$ conflicts admit a common one-point cover. The
proof above excludes exactly that possibility in a first failure.
It does not show why such a cover should exist. For a larger free
row, the link obstruction of §3 and the matching in README §3 must
both hold if that one-point cover exists. For multiple private
labels the clique and $B$ incidences of §4 remain possible as far
as these arguments show. The other orientation is unchanged from
the README.

No computational exclusion or new Lean theorem is used. The proof
depends on the paper transfer in README §2, in particular the
intrinsic selection on the same $D$ for every choice of free row.
The pinned source and published parent were rechecked before this
supplement. The original control command and output are in README §5.
