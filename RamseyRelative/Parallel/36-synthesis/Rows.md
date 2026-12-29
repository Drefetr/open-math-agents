# What high contact costs imply for the other repairs

Fix $1\le k\le d$. Consider the connected hosts of [27 §§2–7][27] for
these parameters and sufficiently large scale, on their specified signing
and boundary. Use a successful sample with added degree $O(h)$ as
obtained in §5 of 27. If using the enumeration in §8 there, include
this degree bound in the acceptance test. The following are **paper
results** on that family.

| Question | On one order | Shared across all eight orders |
|---|---:|---:|
| Minimum $\lvert T\rvert$ after deleting $xv$ | $k$ | $4k$ |
| Minimum with $T\subseteq E$ | $d$ | $4d$ if only $T$ is shared, $8d$ if all five free rows are shared |
| Minimum $\lvert T\rvert$ with $xv$ restored, with or without $T\subseteq E$ | $1$ | $2$ |
| Minimum outside support for repeated class 7 | $d+2$ | $4d+2$ with the last two rows allowed to vary |

The first two single-order entries are from 27. The shared five-row
witnesses even work with $xv$ restored, or after deleting **any one**
of the nine edges of the original direct graph. The shared minima in
the first two rows refer to the problem with $xv$ deleted.

With both old sides left induced, the largest number of mutually
independent new vertices with the **same neighbourhoods on both signs**
is $C-2$. Even on just one sign the optimum remains $C-2$. Restrict
the new neighbourhoods to the exterior and either optimum becomes
$C-3$. Thus even unbounded costs for two different prescriptions can
coexist with nearly the largest possible induced extension.

## 1. The common test and its limits

Use the signed exterior $J$ on $P$ after removing the alternating six.
The old root is $r$ with bare neighbour $p$ and four marked links.
Put $b=C-1$. Tops, nears and lowers are all independent sets in $J$
of sizes $b,b-1,b-2$ respectively. All original link rows hit tops,
and the two on each shore jointly hit nears. On an order $(i,s)$ put
the row $A'$ of link $i$ on sign $s$ at $z$ and the row $A$ of its
shore mate $l$ at $x$. Use $Z=P-(A\cup A')$ and $E=N_{H_s}(p)\cap P$,
where $H_s$ is the entire old side.

After deleting $xv$ the site edges are $xy,yz,zv,yt,uv,vw,wt,tu$.
The rows at $x,y,z,u,v,w,t$ are $A,Y,A',U,V,W,T$. The exact test in
[25 §1][25] and [26 §1][26] has the following equivalent readings.

* Put $B_*=V\cup T$ and $K=U\cup W$. These must be disjoint bipartite
  supports. Both hit tops and nears missing $A$. Also $K$ hits nears
  missing $A'$ or $Y$ and all lowers in $Z$. The independent row
  $Y\subseteq Z$ may overlap both supports. On $B_*$ pin $A'$ to
  $T$ and $Y$ to $V$. Tops missing $Y$ require $U,W,V$ separately.
  Isolates of $K$ can be duplicated. Unpinned isolates of $B_*$
  can go in $V$ alone. In particular this normalization preserves any
  upper bound with nonnegative contact costs, and a restriction
  $T\subseteq E$ is enforced by pinning $B_*-E$ to $V$.
* Fix $Y,U,W,T$ first. Impose their independent-row and edge conditions,
  the $K$ tests and the $U,W$ tests. Then $V$ must be independent off
  $A'\cup K$ and hit all tops missing $Y$ **or** $T$ and all nears
  missing $A\cup T$. This is precisely the preliminary and last-row
  split of [35 §§1–3][35]. Indeed the remaining masks are $yv,vt,xvt$.
  Trace filtering precedes projection onto the legal domain of $V$.

These tests use the formula $|I|+\alpha(J[P-\bigcup_{v\in I}R_v])$
for the largest completion of any independent site set $I$, after
checking triangle-freeness. Only the second reading has the cited Lean
equivalence. Its negative certificate at one preliminary choice has
no force at other choices.

[25 §§2–3][25] gives a necessary obstruction in the focus case with
outside bipartite transversals but no independent ones. Failure on
every order forces some edge $qh$ with $q\in Z$, $h\in A'-A$, and
failure of the two disjoint exchange lists at **every** such edge.
The edge construction has $T=\{h\}\cup L$. Hence on 27 any success
of this form requires $|L|\ge k-1$, or $|L|\ge d-1$ with $T\subseteq E$.
[26 §§2–4][26] instead bounds any all-order failure by $O(\Delta^5)$
exterior labels, all but $O(\Delta^4)$ carrying eight specified triangles,
where $\Delta$ bounds both exterior maximum degrees. This uses neither
outside hypothesis. The degree bound alone says little for 27 since it
has complete joins between large pools. Section 3 below recovers the
three centres of 26 without a global degree bound.

## 2. Which parts of the construction matter

Here are the inputs from [27 §§3–6][27]. They are assertions of the
asymptotic construction, stronger than its finite checks on prescribed
pieces. All labels are terminal. The cap is exactly $C=b+1$.

* The two top supports are indexed by shores. Every top lies in one
  and uses exactly one endpoint of the bare edge $q_0q_1$ outside all
  link rows. In order $(i,s)$ the two tops $K_i^s+q_j$, $j=0,1$,
  satisfy $A'\subseteq K_i^s\subseteq A\cup A'$. Every top support
  budgets one unit per primary point on its shore and per single
  secondary contact there, including all markers and all $p_g$ there.
* The points of $K_i^s\cap A$ are partitioned into targets. In
  particular the whole primary pool at $l$ is one target. Two further
  targets are $\{q_0\},\{q_1\}$. For each target $B$ there are $d$
  families $g=(i,s,B,u)$, $0\le u<d$. Only the primary target families
  are identified across signs. The number $L$ of families is fixed
  with $k,d$.
* In the designated sign a family supplies nears missing $A$ with a
  common core and every choice of one point per edge of a matching.
  Call their union the trace support. The larger near support $P_g$
  also includes the auxiliary list $H_g$. The core is contained in
  $A'\cup\bigcap_{v\in B}N_J(v)$. It includes the marker
  $m_{i,u\bmod k}$, the private secondary pool $S_g$ at $i$ with
  $p_g\in S_g$, the private filler pool $F_g$ completely joined to $B$,
  and $q_{1-j}$ for target $\{q_j\}$. Exactly $p_g$ of its trace
  support lies in $E=\{p_f:f\text{ a family}\}$.
* For a fixed target the first $k$ trace supports are disjoint apart
  from the stated $q$ exception. More precisely, in all $d$ copies the
  only nonprivate trace labels besides that exception are markers,
  list helpers at $i$ and auxiliaries at $i$. All three kinds are in
  $A'$ on the designated sign and tied to this particular $i$. This
  follows from cases 1–3 of §4 of 27. Case 1 uses fresh labels. Cases
  2–3 use the signed helper or a bare auxiliary at $i$. The old
  neighbours in $H_g$ are excluded from the trace support. Its only
  contacts at opposite links are the two ends of the matching edge
  $e_g$, one at each opposite link.
* On either sign every trace of the three ranks is in one top or near
  support. In a top support at most two single units are lost. In a
  near support the budget is $b-1$ and losses in $S_g,F_g$, the
  marker and the $e_g$ unit can be subtracted in full. In particular
  every near there takes both pools and the marker.
* Write $n=h^{20}$. Each pool above has size $\Theta(n)$ at fixed
  $k,d$. In the ambient exterior, apart from the complete joins
  $F_g$ to $B$, all degrees are $O(h)$. In particular one may choose
  a filler avoiding $q_j$ whenever $B\ne\{q_j\}$. No two fillers are
  adjacent. Markers and $p_g$ are reserved against samples between
  them. Ordinary secondary points below exclude the $p_g$.

**Conditional avoidance.** For any independent row $R$ off $A'$ meeting
$B$, each of its $d$ families has a planted near avoiding $R$. Indeed
the core is missed and on each edge one can choose a missed endpoint.
In particular any additional row paying every such miss must touch
each of the $d$ trace supports. This is the same mechanism as in 27.
It will also control the repeated anchor and the unchanged old side.

## 3. Common five-row repairs

**Lower bounds.** For each $i$ fix one sign. If $V$ hits a target of
$K_i^s\cap A$, apply conditional avoidance to $V$ and use $xvt$.
Otherwise $V$ misses $K_i^s$, as does $Y$. By $yv$ they must take
opposite $q$ points. Apply the same argument to the target of the
point taken by $V$. The other point is forbidden to $T$ by $yt$.
Thus the first $k$ demands use disjoint available labels within each
$i$ and across the four different $i$. With $T\subseteq E$ all $d$
use private $p_g$. This gives $4k$ and $4d$ even when only $T$ is
shared. The corresponding upper bounds use the union over $i$ of the
marker rows or primary-target rows in [27 §7][27]. In choosing the
other four rows there, $Y$ is empty and $U=W$ avoids all markers and
$p_g$. The enlarged $T$ is still independent and all hits persist.

Suppose now all five rows are shared. Reversing each order shows that
$V$ misses **every** signed link row by $zv$. Hence $V$ takes a fixed
$q_j$ and $Y$ takes $q_{1-j}$. The $q_j$ families are separate even
across signs. Thus $T\subseteq E$ requires all $8d$ corresponding
$p_g$ for this fixed $j$.

**Attainment.** Set $Y=\{q_{1-j}\}$ and take $V$ to contain $q_j$ plus
one filler avoiding it from each family with $B\ne\{q_j\}$. Take $U=W$
to be three ordinary points from each $S_g$, using the reserved choices
of 27. For $T$ use either all $4k$ markers or the $8d$ points just
specified. Every row is independent and the edges, even $xv$, have
disjoint rows. Both $Y,V$ avoid all link rows.

Now $U,W$ each hit every trace of all three ranks. The row $T$ hits
every top and every near in a top support, since each shore has at
least two selected single units. A near in a near support meets
$V\cup T$ by its filler pool or its designated marker or $p_g$.
The pair $yv$ sees both $q$ points. This proves the five-row test.
It also shows that a prescribed common $T\subseteq E$ works exactly
when it contains all $8d$ points for one choice of $j$, since enlarging
this $T$ within $E$ is legal.

For any single-edge deletion from the direct graph the site independence
number is at most four. Indeed one of the two edge-disjoint matchings
$\{xy,zv,wt\}$ and $\{yz,xv,tu\}$ survives any one deletion. All masks
using $u$ or $w$ are paid. Among the other five vertices every pair
uses an anchor or $t$ or is $yv$. The only triples that can arise are
$xzt,xvt,zvt,yvt$ and no four-set arises. They are paid by the shore
or by $V\cup T$. This proves the stronger assertion about the same rows.

**Exact direct cost.** With $xv$ restored, both $V,Y$ are off both
anchors even on a single order. Thus $yv$ forces them to take opposite
$q$ points. The planted top using the point in $Y$ must meet $T$ by
$vt$, and must do so in $K_i^s$ by $yt$. Hence $|T|\ge1$ on every
order. No single point hits all eight
$K_i^s$. A point meeting both shore supports, other than the $q$
points, has a spoke to each shore. In 27 it has only one per shore
by the core construction, and both are marked by the cross edge.
It therefore misses the anchor union on one sign of that shore.

Take $U=W$ as above, $Y=\{q_0\}$ and $V=\{q_1\}$. One $p_g$ per shore
in $T$ pays $vt$ on all tops, and $xvt$ is no longer a mask.
On just one order take only the $p_g$ on the anchor shore and add to
$V$ an opposite primary. This is independent since both points lie
together in a planted top on the opposite shore, and the added point
misses both anchors. All remaining tests hold as before.

**Independent check via 26.** Start instead with the cover
$Y_0=\{q_0\}, V_0=\{q_1\}$. Use the plain matching endpoints of any
one family. They have no boundary contacts and all incident edges
are bare. Each label sees $O(h)$ such endpoints, and each endpoint
has total degree $O(h)$. Delete neighbours of the two $q$ points.
In the ambient exterior each radius-two ball centred at a remaining
endpoint contains at most $O(h^2)$ endpoints. Three mutually separated
points therefore exist among $\Theta(n)$ choices. The same three
centres work on all orders in [26 §2][26], with identical neighbourhoods.
This gives a separate common repair without optimizing $T$.

## 4. Exact price of enlarging the outside support

Use [29 §1][29] with link $i$ repeated twice, mate $l$ once. Here the
repeated row is $A'$ in our notation. The outside rows $Y,V$ lie in
$Z$ and together hit all tops. Each of two disjoint independent rows
$R,S_0$ off $A'$ must hit all tops missing either outside row and all
nears missing their union. These conditions are exact for class 7.

The two planted tops force the $q$ edge into the outside support, split
between the rows. Both tops therefore require $R$. Since $R$ misses
$A'$ and cannot take both $q$ points, it hits some target of
$K_i^s\cap A$. Conditional avoidance gives $d$ nears missing $R$.
Their trace supports contain no $q$ point, and off $A'$ they are
private by §2. Thus $Y\cup V$ needs $d$ additional labels. Across
the four repeated links these demands remain disjoint, giving $4d$
additional labels if the outside support is shared.

For attainment take $V=\{q_1\}$ and $Y$ consisting of $q_0$ and one
filler avoiding it from each of the $d$ primary-target families at $i$.
These families are the same on both signs. For a shared support include
the analogous fillers for all four $i$ in $Y$. The rows are legal.
For each of $R,S_0$ take

* one primary at $l$ and one primary on the opposite shore,
* one ordinary point in every $S_g$ based on the opposite shore,
* one filler from every family on the shore of $i,l$ except those
  $d$ primary-target families at $i$.

Use different points for the two rows. No prescribed complete join
is internal to either choice. All filler targets here are on the
first shore or are $q$ points, and the only target containing a chosen
first-shore primary was excepted. Thus boundedly many greedy choices
from linear pools avoiding $O(h)$ remaining neighbours suffice. All
choices miss $A'$. Each row hits every top and every near except
possibly nears in the excepted supports, where $Y$ takes a filler.
This proves both optima. The excess of one in the 920-label control of
[33 §2][33] can therefore be arbitrarily large even with $k=1$. The
failure of class 7 in [29][29] has a different quantifier, over all
admissible supports.

## 5. Exact induced extensions

Here a gain of $t$ means adding $t$ mutually independent vertices to
the old side $H_s$, preserving it induced, with triangle-freeness and
independence cap $C$. Common gain uses identical rows of neighbours
on both signs. No signing of the resulting graphs is claimed.

### The upper bound on a single sign

Fix a link $i$ adjacent to $r$ on this sign. Suppose one new row
contains $i$. It misses $r$ and $A'$ by independence. The two planted
tops plus $r$ are old independent $C$-sets, so the row must meet a
target in $K_i^s\cap A$. By conditional avoidance there is a missed
near. We can choose it so **one opposite link is missed both by the
row and by the near**. Indeed the row can contain at most one opposite
link, since one is matched to $i$. If it contains one, take on $e_g$
the endpoint attached to that link, which the row must miss. Otherwise
take any missed endpoint. The other opposite link now works by §2.
This near, that opposite link and $r$ form a missed independent
$C$-set, since $r$ has no opposite spoke on this sign. This is
impossible.

Both root-adjacent links are therefore available together with every
new vertex, giving $t\le C-2$. This strengthens the common-row argument
of [34 §1][34] for the present family. In 34's Matching construction
one sign alone allows $C$. With exterior-only contacts one can add
$p$ and a whole shore to the new vertices, giving $t\le C-3$.

### Constructing enough independent rows despite the complete joins

We adapt the sampling argument of [34 §1][34]. Write $\sigma,\phi$
for the constants of [27 §5][27], so $|S_g|=\sigma n+O(1)$,
$|F_g|=\lfloor\phi n\rfloor$ and $L\phi<10^{-6}\sigma$. Put
$a=\lfloor\sigma n/100\rfloor$. Take $t=C-2$ or $C-3$ new vertices.
In the first case include $r$ in one row and $p$ in a different row,
and forbid $E$ in the latter. These are all boundary incidences.
We claim we can choose the exterior incidences to satisfy the following
three conditions in addition to independence in the ambient exterior.

1. Any $1\le v\le a$ new vertices see at least $8v$ points in
   **each** $S_g$ and at least $8v$ in the union of the two primary
   pools on **each** shore.
2. Any $1\le u\le a$ exterior labels see at least $4u$ new vertices.
3. Every $a$ new vertices see at least one of any $a$ exterior labels.

For each $g$ assign $16|F_g|$ different new vertices to $g$, with
disjoint assignments. In their rows allow $F_g$ and all nonfillers
outside its target $B$. Other rows allow every nonfiller and no filler.
The one exclusion of $E$ still applies. The total number assigned is
less than $a/4$. On each allowed domain the induced ambient maximum
degree is $O(h)$, since every complete join is avoided. In test 1 each
row has at least two thirds of any $S_g$ up to constant losses, and
at least one whole primary pool per shore, before excluding $8v$
destinations. In particular there are $\Omega(n)$ remaining choices.

Sample allowed incidences independently with probability $h^{-19}$.
For test 1 after any such exclusion the mean is $\Omega(vh)$.
For test 2, use the unassigned rows for nonfillers and the rows of
group $g$ for labels in $F_g$. Within each source class of size $w$,
exclude any $4w$ rows of its destination group. Even in a filler group
there are at least $12|F_g|$ choices left per source. Thus the mean
is $\Omega(wh)$ in each nonempty class. The groups are disjoint, so
these bounds add. In test 3 both unassigned rows and nonfillers account
for at least half of their respective sets, giving mean $\Omega(nh)$.
The binomial lower tail keeps half of every mean simultaneously with
probability tending to one. The first two tests have $\exp(O(v\log h))$
and $\exp(O(w\log h))$ choices including exclusions, the third
$\exp(O(n))$. All constants may depend on $k,d$.

For clarity, put $D=O(h)$ for the maximum degree **within** any
allowed domain and $\rho=h^{-19}$. The probability of two distinct
old edges sampled in a given row is at most
$$
 O((nD)^2\rho^4+nD^2\rho^3)
$$
by disjoint pairs and wedges. For a fixed exterior label, the probability
of being on a sampled edge in two distinct rows is $O(n^2D^2\rho^4)$.
These bounds tend to zero even summed over $O(n)$ rows or labels,
since $n=h^{20}$. Erasing both incidences of every such internal
edge therefore costs at most two per row and one per label. Positive
counts survive every exclusion above, proving the claim. The rows
also remain independent when the prescribed boundary incidences are
included.

### The cap check

Fix a sign and take an independent set with $\ell\ge1$ new vertices,
old exterior part $I$ and at most three boundary points by the boundary
perfect matching. If $I$ is empty the exterior-only case is immediate.
For common gain $C-2$, any boundary triple contains $r$ or $p$ and
excludes at least one new vertex. If $1\le|I|\le a$, test 2 excludes
at least $4|I|$ new vertices, enough to pay for $I$ and the boundary.
Otherwise test 3 gives $\ell<a$. We can assume $|I|>b-.01n$ since
smaller sets fit even with all $\ell$ new vertices and three boundary
points.

We spell out why the support estimates of [27 §6][27] apply at this
larger deficit. If a plain matching pool $M_g$ supplies at least the
threshold $e$ of 27, its large-set test bounds the nonfiller outsiders
of $P_g$ by $(2L+4)e+O_{k,d}(1)$ independently of the deficit. Otherwise
the nonprimary contribution is below $.001n$ for sufficiently large $h$.
Since $b\ge2n$, a primary on some shore supplies at least the threshold
$\lceil\delta n\rceil$ even after removing private destinations.
Both unassigned primaries on the opposite shore then supply fewer
than that threshold each. Thus the top support of the first shore
has fewer than $.01n$ outsiders, as required for the expansion tests.

In either case write $j$ for the total outsiders. The separate
nonfiller and filler charges of 27 give losses of at least $10j$
in the primary pools of the dominant shore or in $S_g,F_g$ of the
dominant family. These losses are fully deductible from the corresponding
budget. Test 1 gives losses of at least $8\ell$ in those same pools.
Allowing overlap gives
$$
 |I|\le b+j-\max(10j,8\ell)\le b-4\ell.
$$
Consequently $|I|+3+\ell\le C$. This proves the two common lower
bounds, and hence both single-sign optima as well.

## 6. Remaining question

The calculations use conditional matching families and abundant pools
on one specified signing. They give neither a bound on $T$ independent
of the host nor an all-order obstruction to arbitrary $T$. The open
step for this edit is to produce **one** passing preliminary choice and
one last-row transversal on **some** order of a general focus host, or
exhibit a genuine failure with those quantifiers. A failed edit would
still leave other site graphs, other extensions and the unrestricted
Ramsey comparison open. None of the results above supplies the
original deletion ledger with a uniform gain.

[25]: https://github.com/Drefetr/open-math-agents/blob/ddecd80ecb7bea0c5257031c8bbfb45a564e4e7a/RamseyRelative/Parallel/25-supports/README.md
[26]: https://github.com/Drefetr/open-math-agents/blob/acd5a83264b3c241b6b0332a087dc4c7d0c66e30/RamseyRelative/Parallel/26-resistance/README.md
[27]: https://github.com/Drefetr/open-math-agents/blob/11d0acd30cb3a5ade6bc91ea97ff31dc8527c7c1/RamseyRelative/Parallel/27-contact/README.md
[29]: https://github.com/Drefetr/open-math-agents/blob/f7917e77ce120e8e4b208ff219ec6cc8992f7825/RamseyRelative/Parallel/29-packing/README.md
[33]: https://github.com/Drefetr/open-math-agents/blob/f6ef49aef8c2686b0facf1094caf7ea4e99ef036/RamseyRelative/Parallel/33-search/README.md
[34]: https://github.com/Drefetr/open-math-agents/blob/66deb38ebb115e0cc9cf812cf7baecbd331178d2/RamseyRelative/Parallel/34-referee/README.md
[35]: https://github.com/Drefetr/open-math-agents/blob/c7457136036f0e7ce98003d7df4e321bd1f1d187/RamseyRelative/Parallel/35-lean/README.md
