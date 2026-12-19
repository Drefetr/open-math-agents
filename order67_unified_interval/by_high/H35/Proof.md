# H35 · Simultaneous inequalities and certificates

## Scope

Assume the completed reduced noncolourable order-67 host in [MiddleAudit](../../integration/MiddleAudit.md),
[Proof](../../integration/Proof.md) and [JointProof](../../integration/JointProof.md).
It is $K_4$-free, has diameter at most two, degrees between six and thirteen,
no nonempty partial signing giving both signs in every touched triangle,
and no safe fourteen. A safe set contains neither a triangle nor an
ambient bare edge. Edges in ambient triangles are marked. Preserve these
labels on every restriction. In particular a good colouring of a
restriction gives two triangle-free comparisons by taking one colour and
all inherited bare edges. In each, independent sets are safe in the host.
For this implication every triangle of the host on retained vertices
still has both colours.

Use $b,h$ for bare and marked degrees, $w=2b+h$ and $W=\sum w$.
Here 35 vertices have $b\ge6$. A minimal marked witness $Q$ is
edge-minimal for failure of the good colouring, discarding isolates.
Write $A$ for the union support of all such witnesses, $a=|A|$,
$U=4a+E/2$ for the number of edges of their union and
$I=4a+e/2$ for the induced marked count on $A$. A single witness
has its own $M$ edges and excess $2M-8|V(Q)|$. Its minimum degree
is eight. Every witness in an inherited restriction was already a
witness. No signed predecessor is used.

Let $r=32-a$ be the number of inactive lows and $m$ the number of
mixed highs. In code the class labels I and M denote these two
vertex classes. Together with $A$ they form $C$, the $n=32+m$
vertices of positive marked degree. All other vertices are pure highs
$Y$. The full placement input gives $m\le1$. By the signing argument
each component of a positive marked link is nonbipartite, hence $h\ge5$.
All marked edges are internal to $C$. For a positive vertex let $R$
count bare neighbours in $C$, and let $t=b-R$ count pure neighbours.
For a pure vertex put $p=|N(y)\cap C|$, $t=b-p$. Put
$B=\sum_C R/2$ and $W_C=\sum_C w$. In particular $B\le(32\cdot5+8)/2=84$.
This $B$ includes both inactive positions and mixed highs.

Let $c$ count marked edges leaving $A$, $D=\sum_A(5-b)$,
$u=\sum_A(13-b-h)$, and $S,T$ be marked degree sums of inactive
and mixed vertices. Thus $D=e+c+u$ and $\sum_A(h-8)=e+c$.
The placement has pure excess $X=\sum_Y(b-9)_+$. The caps used by
[Model.py](Model.py) are

$$
 V=18a-D-u+18r-|S-8r|+26m-T,\qquad
 W_*=V+18(35-m)+2X.
$$

Indeed inactive width is at most both $10r+S$ and $26r-S$.
Thus $W_C\le V$, $W\le W_*$. Round $W_*$ down to the residue
$8a+e+c+S+T$ modulo four since each bare edge contributes four.
The fourth argument of `system`, called U in the inherited interface,
is a cap on $W$, independent of the union edge count.

## Hitting and residual comparisons

Suppose one witness omits $s$ actives, including $q$ specified
independent actives. Comparing to the union costs at least
$8s-2\min(\lfloor s^2/3\rfloor,q(s-q)+\lfloor(s-q)^2/3\rfloor)$
in excess. Indeed the sum of union degrees on the deleted set is
at least $8s$, with internal edges counted twice. Use Turán on
the full omitted set and on the positions outside the independent set.
For order 27, the supplied Round 17 bound also gives
$U\ge125+8s-\lfloor s^2/3\rfloor$. The present prices need only
the older order floor 25 and individual excess floor 16, raised to
20 at orders 29–31 by [PathRank](../../simultaneous_selection/round5/PathRank.md).
The checker tests every $q\le s\le a-25$ against these floors.

| $a$ | cap on $E$ | sufficient independent hits $q$ |
|---:|---:|---:|
|30|24|1|
|31|26|1|
|31|34|3|
|32|26|1|
|32|30|2|
|32|34|2|
|32|38|3|
|32|40|4|
|32|48|5|

When $q=1$ every active deletion leaves a colourable restriction.
At $a=32,E\le20$ this also makes every witness spanning, contradicting
[Path32](Path.md). The historical greedy length $j$ is kept in
the key. The last surviving witness omits at least the preceding
$j-1$ deletions. We never infer that every deletion succeeds from $j=1$.

For a pure root $y$, $F=N(y)$ is independent. On deleting $y,F$
there are $N=66-b$ vertices, and the total width is exactly
$W-2\sum_F w$. Each comparison has independence number at most
twelve since $y$ could be added to any independent set. Let $T_i(N)$
denote the imported triangle-free edge floor for independence at
most $i$. If $p\ge r+m+q$, the $q$ guaranteed active hits suffice.
The row `sh` then requires
$W-2\sum_F w\ge4T_{12}(N)$.
For $q=1$ and fewer guaranteed hits use the [singleton bound](../../inactive_recurrence/round5/README.md).
When $F$ misses $A$, delete a further active, losing at least sixteen
width units. Use $4T_{12}(N-1)+16$ and restore the difference in
proportion to the fraction of the $p$ neighbours that are active,
rounding that extra cost down per incidence. For $p=0$ use no refund.

For $q>1$ and too few guaranteed hits use
$4T_{12}(N-1)+18$ if the excess cap is at most 42 or $p>r+m$.
In the latter case a surviving union loses at least eight in excess
so it also has excess at most 42. Use the [common vertex](../../active_contacts/Partners.md)
of degree at least nine. Otherwise use $4T_{12}(N-2)+38$.
Above excess 42 a union on at most 32 vertices has a degree at least
ten. Its deletion reduces the excess by at least twelve if any witness
remains, after which one common degree-nine deletion suffices.
Earlier termination gives at least the same bound by the $T_{12}$
increments. These arguments are the [terminal comparisons](../../active_contacts/round5/README.md)
with no relabelling. The row `combined` sums all pure-root slacks
with the actual $W$ in place of the cap.

### Second deletions with the same positive positions

For the guaranteed-hit roots put $K=n-p$. The sum of residual degrees
on the $K$ remaining positive vertices in the two comparisons is

$$
 B_C=W_C-2\sum_{v\in F\cap C}(b_v+h_v+R_v)-2\sum_{v\in F\cap Y}p_v .
$$

A removed positive position loses its width and the contacts at its
positive neighbours, totalling $w_v+h_v+2R_v$. A removed pure
position loses the indicated bare contacts. Independence makes these
sums exact. For $0\le i\le12$ use the feasible orders in
$f_N(i)=2(i^2+T_{11}(N-1-i))-Ni$ and put
$g_N(u)=\min_i(f_N(i)+ui)$. In a residual comparison
$\sum f_N(d)\le0$ by summing one more closed-neighbourhood deletion.
For $u>v>0$, summing the two comparisons gives the row `res`

$$
 v(W-2\sum_F w)+(u-v)B_C\ge2K g_N(u)+2(N-K)g_N(v).
$$

Use the two width caps in this inequality. It holds for every chosen
slope pair. Selection of a subset never requires optimality. See
[Residual](../../simultaneous_selection/round5/Residual.md) for the
tables and the single-comparison derivation.

For $q=1$ we also sum over every active deletion. The inherited
`phi` row is the [convex deletion inequality](../../inactive_recurrence/round5/README.md)
on 66 vertices. Here is the additional row `cprice`. Fix the deleted
active $x$, and in either comparison let $d_i,P_i$ be degree and
degree into $C'=C-\{x\}$. At root $i\in C'$ the closed deletion
leaves $N_i=65-d_i$, $K_i=n-2-P_i$. Its edge slack $s_i$ above
$F_i=T_{12}(N_i)$ is the comparison edge count less
$\sum_{j\sim i}d_j+F_i$. The positive degree sum $B_i$ in this
residual satisfies

$$
 \sum_{i\in C'}B_i=(n-1)\sum_{i\in C'}d_i
       -\sum_j P_j(P_j+[j\in C']d_j).
$$

Indeed the degree of the removed root cancels the incidences back
to it from its independent neighbourhood. At rate $r'=0,15,25$,
$200s_i+2r'B_i$ is at least the largest rounded-down value

$$
 \frac{2r'}{u-v}
 (K_i g_{N_i}(u)+(N_i-K_i)g_{N_i}(v)-2vF_i)
$$

over the selected slopes with $100(u-v)\ge r'v$. Use zero at rate
zero. This follows from the one-comparison inequality and $s_i\ge0$.

Summing gives the available term $100(n-1)(W-2w_x)$ for the two
colours. Subtract at each positive vertex in each comparison
$200(P_i d_i+F_i)$, the slope charge, and
$2r'(P_i(P_i+d_i)-(n-1)d_i)$. Minimise the sum for the two
colours over all splits of the remaining marked degree, keeping all
$t$ pure contacts. A pure vertex pays $400d_iP_i+4r'P_i^2$ in total.
In aggregating deletions, a surviving positive vertex loses a marked
edge at most $h$ times, a bare edge at most $R$ times. Take only
favourable changes at these multiplicities unless $n=a$, when the
multiplicities are exact. A pure vertex loses an edge at most $p$
times and this always weakens its cost. This proves the implemented
upper bound on the available slack.

## One table for the positive and pure vertices

Use the incidence construction and lemmas of [System](../../inactive_recurrence/round5/README.md)
and [High](../../inactive_recurrence/round5/High.md) with the following
specifications. Only the columns of [System.py](../../inactive_recurrence/round5/System.py)
requested with H=35 are used, with the changes in [Model.py](Model.py).
There is no strict surplus row. The old full columns are replaced.
The contact prices in this proof use no optimisation over an assumed
realisation of a passing projection.

Vertex columns represent $C$ by class, $b,h,R$ and link size $L$ in
edges, and $Y$ by $b,p$. The equality rows count the classes, $X,D,e+c,u,S,T$
and match both ends of all $Y$–$C$ and $Y$–$Y$ incidences. Within each
positive type match also the sum of $L$ over all its pure slots.
A diagonal pure edge contributes twice. The $C$-neighbours of every
pure root include inactive lows when present. [Inactive](Inactive.md)
enumerates their joint overlap tables separately. Passing this enumeration
never earns a deletion. All such tables must still obey the same incidence
inequalities. In particular the two lows cannot use different copies
of any pure slot or different totals on the two sides of the cut.

For $F=N(y)$ define $B',M'$ as bare and marked contacts of each
positive outsider with $F$. Set $S_0=\sum B'$, $M_0=\sum M'$,
$J=\sum_{F\cap C}R$, $\delta=\sum(2-B')_+$ and
$\tau=\sum(B'+M'-2)_+$. We have
$S_0=J+\sum_{F\cap Y}p$, $M_0=\sum_{F\cap C}h$,
and $S_0+M_0\ge n-p$ by diameter. This last test is `diam`.
The three clipping inequalities are
$\tau\ge S_0+M_0-2(n-p)$, $\tau\ge M_0-\delta$ with each of
two upper bounds for $\delta$. The cost column carries $2\tau$.
The [anchor](../../pure_neighbourhoods/AnchorDemand.md),
[family](../../pure_neighbourhoods/Families.md) and
[clipping](../../active_contacts/PureClipping.md) bounds are applied
with at most $m$ mixed positions, and at least $\max(0,p-m)$ lows.
Use the low-anchor limit $17-b$ at $b\ge10$, including the incidence
test `needM`. The raw floors on $\sum_F(b_v-1)$ are 61, 73, 82
and 99 plus the inherited low-position correction at thirteen.
For the cap-two test $S_0+\delta\ge2(n-p)$ use the respective
caps 51, 37, 26 (25 without a mixed high), 13, and also
$2(n-p)$ and $n-p+z_{\max}$ where the zero caps are 17, 8, 3, 0.

### Restoring users simultaneously

Zeros have $B'=0$, singles $B'=1$. After removing positions from
$F$, users whose bare anchors were removed can be inserted together
provided they have no bare pair, no internal triangle and no pair
forming a triangle through a retained position. These conditions
enumerate every obstruction because $F$ is independent. Charging
conflicts also through deleted positions is conservative. In particular
one group of singles with the same anchor is independent and has
size at most $14-b$. Each anchor has capacity at most its $R$ or $p$
as appropriate. This gives the `toC` bound and the unrefined `pin` bound.

At 11 and 12 use [the enumerator](../../inactive_recurrence/round5/Refine.py).
Write $z,i,j'$ for zeros, singles at pure anchors and singles at
positive anchors. Use $\delta=2z+i+j'$ and
$k=(i-(b-p))_+ + (j'-p)_+$. Its old population limit is one larger
than necessary here, a relaxation. The conflict payment is at most
$B-J+\sum_{F\cap C}L$ since the $J$ distinct bare edges touching
anchors are unavailable. At twelve require $\binom{z+k}{2}$ as in
High. The $zk$ zero-to-double payments alone require at most
$B-J+M_0-z$ in available resources. Indeed zeros form a clique
and each single's marked contact can witness at most one such
conflict. Each zero has at least one marked contact by diameter.
At eleven use [Eleven](Eleven.md) for all four strengthened terms,
including the marked contact budget and the degree check. The row
`conflicts` sums the individual budgets with actual $B$, allowing
an extra $B$ for each pure vertex of other degrees. The original
dominance reductions at fixed $z$ enlarge $\delta$ and decrease
$j'$, conflict demand and $k$, so preserve all these relaxations.

Keep the three-zero inequalities of System, including the loss of at
least one $\tau$ per double. Also, with three zeros at twelve each
zero pair needs a marked witness. Their three nonempty witness sets in
$F$ are disjoint by $K_4$-freeness. At least $(6-p)_+$ pairs have a
unique witness. A single cannot have that witness as bare anchor.
Dropping it would allow the pair and single to be inserted, as the
single misses both endpoints by bareness. Thus $j'\le2(p-(6-p)_+)$.

For the `busy` rows a zero at twelve has at least $k+z-1$ distinct
conflict neighbours in $C$ outside $F$ and a marked hit into $F$.
Two such hits give $t\le12-k-z$. With just one hit at an anchor
of $F$, at most $h-3$ of these conflicts can go through it, using
the degree cap in the nonbipartite triangle-free link of the zero.
The rest use $R$, giving an even stronger bound. Thus $k+z\le12$
if $z>0$. For each threshold $i\le k+z$ the $z$ uses require
$t\le12-i$. A positive vertex can be outside $F$ at most $|Y|-t$
times. The same counting applies to the three-zero rows with their
more restrictive eligibility $t\le9-k$.

### Positive starts and the repair debit

Use the doubled floor $F_v$ of [MiddleAudit](../../integration/MiddleAudit.md)
at the actual degree, with eight guaranteed critical positions on
$A$. In [Contacts](../../active_contacts/Contacts.md), start only in $C$.
The raw supply through a positive middle is
$2R(b-1)+h(w-1)$, through a pure middle $2p(b-1)$. Remove two
orientations per edge of the marked link, isolated marked paths and
clipping, in particular $2\tau$ per pure endpoint. All endpoints
of marked paths are in $C$. For `rank` charge $3h$ in place of
$2L$ by global triangle rank. For `angle` charge the maximum of
$2L$ and $3h+[h\text{ odd}]$ on actives, or of $2L$ and
$\min(3h,4h-10)$ elsewhere by the completion lemma. In `cap`
and `cap2` replace supplies going to pure endpoints by $4(n-p)$
at each, leaving $2R(R-1)+2hR+h(h-1)$ and $2p(p-1)$ respectively
before closure charges. The actual surplus row is $\sum_C(2L-3h)\ge0$.

Locally, at each positive start the floor is at most
$17h+8R+6m+\sum_{y\in N(v)\cap Y}2(b_y-1)-2L$.
A low middle contributes at most 17 on a marked first step or 8
on a bare first step. A mixed middle adds at most six to either
bound. Each triangle at the start costs two. This proves `local`
and the link upper limit obtained by crediting 24 per pure slot.
Also $h\le L\le\lfloor(h-1)^2/4\rfloor+1$ by nonbipartite
components and the shortest odd cycle bound, and $L\ge10$ on $A$
by the small critical links. Interpolation between endpoints and
both integers bracketing the kink of the maximum covers every feasible $L$ both on vertices
and on the incidence sums.

For a saturated start $v$ the floor allows two deficit units per
position in the safe thirteen $N(v)$. A positive deficit assigns
two units at a unique bare hit, one at each end of a unique common
edge, or one at the centre of a common three-vertex path.
At a marked position $y$ charge one unit less than allowed.
Any two assigned users must be adjacent, or both could replace $y$.
A bare repair is alone, and at most two nonbare users can be assigned
by $K_4$-freeness. A bare repair to a pure user is paid for by a
zero with just one marked contact at the corresponding pure root.
Use the single-contact bounds of Eleven and the inherited caps,
including zero reimbursement for three zeros at twelve.

Here the rows `inc` and `inc2` allow **$hR$ credits** per positive
middle. Index them by a marked first edge and a bare continuation
inside $C$. A bare repair to $C$ uses its own credit. For two
nonbare users $x,z$ assigned at $y$, their edge is marked through
$y$. After removing $y$ they must still conflict through some
$w\in N(v)-\{y\}$ or both can be restored. The edge $wy$ is absent
by $K_4$-freeness. Thus $w$ is isolated in both common graphs for
$v,x$ and $v,z$, since all nonisolated positions other than $y$
would be adjacent to $y$. If $vw$ is marked, pay half from each
isolated marked path through $w$. Each user has at most two
assignments. **If $vw$ is bare**, pay from the credit for $y,v,w$.
It cannot have paid for a bare repair, since $y,w$ have the adjacent
common pair $x,z$. There is at most one collision at $(v,y)$.
This covers the bare-spoke possibility without assuming both paths
marked. The smaller credit $h[R>0]$ in the earlier Refine discussion
is not used here. The H35 placement input uses Next and System
without that row. Any use of the smaller credit elsewhere would
need its own justification.

This saves $h$ per saturated positive start subject to the indicated
credits. Use either the actual closure charge $2L$ or the global
rank charge $3h$. Neither of these two rows also uses the isolated
paths to pay for the stronger angle bound.

## Integer contradiction

A physical graph would yield a nonnegative column vector with the
stated equalities and all remaining rows bounded below by their
right sides. The total column mass is at most
$67+435+35+2\cdot35\cdot13^2<13000$ by vertex, edge, block
and clipping counts. Each price in [Prices.json.gz](Prices.json.gz)
lists the six system arguments followed by sparse zero-based indices
into the equality labels then inequality labels, each sorted by
Python string representation. Missing entries are zero.
For the matrix $A$ and right side $d$ let $c$ be the row giving
$2B$, i.e. the negative of the row labelled B. At scale $s=10^{11}$
require $p_i\le0$ for every lower-bound row. Compute
$\epsilon=\max(0,\max_j(sc_j-p^T A_j))$ using integers. Then

$$
 B\le\left\lfloor\frac{p^T d+13000\epsilon}{2s}\right\rfloor .
$$

[Dual.py](Dual.py) checks this column by column. [Check.py](Check.py)
independently accumulates the weighted rows and checks equality of
the affine bounds before substituting the six variable right sides
for each placement. A negative result is a contradiction to $B\ge0$.
The verifier has no dependency on solver tolerances or reported
infeasibility. All comparisons and restorations here are outside Lean.
