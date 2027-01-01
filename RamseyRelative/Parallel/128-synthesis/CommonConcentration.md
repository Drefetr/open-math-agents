# Common deletion and concentration of all surviving returns

**Scope correction.** The global small-payment branch in §4 is
excluded asymptotically by [PaymentCeiling §2](PaymentCeiling.md).
For a nonvacuous use, [RecipientSwaps §4](RecipientSwaps.md)
proves the common deletion independently and gives the one-sided
hypotheses sufficient for §§5–6. The finite tests stand.

In [ExchangeMatching](ExchangeMatching.md) an obstruction could
use a different projected matching for each exterior selection.
Here one deletion works before the selection, the projections,
and even the split rows are chosen. In the small net payment
case it forces a large contact concentration on **each** of many
fixed disjoint reference sets. A cut test in the original graph
then suffices for a strict order gain. The sets to be tested can
be specified by small lists of actual blockers.

## 1. A finite common deletion

Use a four-clique-free graph of safe rank $C$. Freeze its bare
edges and triangles. Write $d_F=C-|F|$ for safe sets and
$c_F(Y)$ for the fewest omissions from $F$ admitting a disjoint
safe $Y$. Assume
$$
 c_F(Y)\le |Y|+d_F+d_V+H\quad
 (F,V\text{ disjoint safe},\ Y\subseteq V).                       \tag{1}
$$
One can always use the maximum nonnegative net payment for $H$.

Fix a safe reference $F$ and an exterior $U$. Suppose a set
$L\subseteq F$ contains every point of every blocker on $F$ of each $x\in U$.
A blocker is a bare singleton or two points making a triangle
with $x$. Each $s\in L$ must have bipartite link on $U$, meaning
$G[N(s)\cap U]$ is bipartite.

For integers $b,h\ge1$ let $B$ consist of all $x\in U$ with at
most $b$ disjoint blockers in a maximum packing. Then
$$
 |B|\le (|L|+h d_F)
           \left(2^{2b}h^{2b-1}+C/h\right).                       \tag{2}
$$
The endpoints of a maximal packing cover the blockers.
Choose at most $2b$ covering labels per candidate, padding to
$2b$ by private labels. Independently colour each label uniformly
among $h$ bins and choose one of its two link shores fairly. At a
private label use an independent fair acceptance bit. A vertex
survives if all its labels have the same colour and accept it
by the shore or bit. The probability is $p=2^{-2b}h^{1-2b}$.
Two adjacent vertices sharing a label cannot survive together.
Other adjacent vertices survive in the same bin with probability
$p^2/h$. Thus the disjoint union of induced bins has expected
order $p|B|$ and expected twice-edge count at most
$p^2 |B|C/h$ by the degree bound $C$.

An independent set in one bin can enter $F$ after omitting
all real labels of that colour. Summed over bins this gives
independence at most $|L|+h d_F$. The random-order independence
bound and Cauchy give expected independence at least
$p|B|/(1+pC/h)$, proving (2) for the stated hypothesis.
This quantitative form of [ExchangePrices §5](ExchangePrices.md)
charges the cost of removing **all** cheap users.

## 2. The small sets to test

Take reference sets $F_i$ disjoint from an exterior $U_0$ on
which **every** user has $b+1$ disjoint blockers on **each**
$F_i$. For each user and reference choose such a list arbitrarily.
The following holds on every originally safe $W\subseteq U_0$.
Set $D_i=d_W+d_{F_i}+H$.

On each $F_i$ start with no points removed. As long as some
$x\in W$ has two disjoint blockers on the remaining set, reserve
both and remove their points. An owner may repeat. After $a$
steps the set of at most $a$ owners needs at least $2a$ omissions
on $F_i$ by disjointness. Thus $a\le D_i$ by (1). The resulting
$Z_i$ of removed points has order at most $4D_i$ and
$$
                  c_{F_i-Z_i}(x)\le 1\quad(x\in W).               \tag{3}
$$
Indeed pairwise intersecting singletons and pairs have a common
point unless they include the three edges of a triangle, impossible
in the link of $x$. Empty families have price zero. At least $b$
of the $b+1$ chosen blockers at **every** user therefore meet $Z_i$.
The lists could even be chosen after this cleaning.

For a set $Z$ of labels let $A_i(Z)$ be the users in $U_0$ whose
chosen list on $F_i$ has at least $b$ entries meeting $Z$. Thus
$$
                  W\subseteq\bigcap_i A_i(Z_i),\qquad
                  |A_i(Z_i)|\le C|Z_i|/b .                         \tag{4}
$$
The last bound counts actual incidences to distinct labels per
user. This is a restriction on the **whole** selection, including
its points on alternating paths. Even for one reference,
$\sum_{s\in Z_i}\binom{|W\cap N(s)|}{2}$ is at least
$\tfrac12(b^2|W|^2/|Z_i|-b|W|)$ for $W$ nonempty, by convexity
applied to exactly $b$ chosen incidences per user.

There is an additional compatibility restriction across selections.
Fix the lists once. For $b\ge3$, no three pairwise disjoint
choices of $Z$ on the same reference have a common user in
their three $A_i(Z)$. Indeed the list has at most $2(b+1)$ points,
whereas three disjoint hits require $3b$ points. Alternatively
using (3) directly gives the same restriction with $b>2$
regardless of list choices.

## 3. A cut paying for the installation

Use a split with a triangle-free site graph $Q$ replacing
everything outside $U_0$. Keep $G[U_0]$, attach sites to safe
rows, and require adjacent sites to use disjoint rows. No old
bare edge gains a tip, the graph stays four-clique-free and site
edges are bare. For an independent $j$-set $J$ of sites let
$U_J$ remove from $U_0$ the isolates within each requested row
of a site in $J$. Such points cannot occur with that site.

Suppose $|Q|>n-|U_0|$. For each nonempty $J$ list on each $F_i$
all sets $Z_i$ obtainable as unions of at most
$\lfloor j-1+d_{F_i}+H\rfloor$ disjoint pairs of disjoint blockers
as in §2, using owners from $U_J$. It suffices that
$$
              \left|U_J\cap\bigcap_i A_i(Z_i)\right|
                              \le C-j                               \tag{5}
$$
for all these choices. One may weaken this by using any upper
bound on the number selectable inside the intersection. For
example subtract the number of disjoint original conflicts or
edges lying inside requested rows, in one joint packing there.

Indeed an excess gives $W$ with $d_W<j$, so the §2 choices
apply and all its points survive the intersection. They avoid
each of the subtracted conflicts or row edges. This contradicts
the test. Thus (5) funds a strict order gain. A further common
deletion costing less than the order surplus may be applied
before the test, restricting the rows. Alternatively check (2) of
[ExchangeMatching](ExchangeMatching.md) only for selections within
these intersections. Each successful exchange decodes that selection.
The list of small sets may be large. We make no claim that
enumerating it is efficient.

## 4. Paying for the common deletion at Ramsey order

At the least failing cap take $n=L(C)>M(C)$, where $M$ is the
triangle-free order function. Suppose (1) holds with
$H=\lfloor C^{1-\epsilon}\rfloor$ for fixed $0<\epsilon<1/2$.
Put $\delta=\epsilon/20$ and $r=\lfloor C^\delta\rfloor$.
Use $r$ successive disjoint intrinsic maxima $F_i$, beginning
with any maximum. Their deficits are $O(\sqrt{r C\log C})$
by [RankLoss](RankLoss.md).

**One deletion for every bank.** There is a common exterior
$U_0$ missing $O(C^{2-\sigma})$ points for some fixed
$\sigma>0$, on which every user has at least four disjoint
blockers on every $F_i$. In particular one may take $b=3$.
Here are the details, since meeting every blocker is weaker
than containing all its points.

Apply [BankCompletion §§1 and 3](BankCompletion.md) to $F_1$.
Writing $\rho=\epsilon/400$, all but $O(C^{1-\rho/8})$ points
have bipartite links on one exterior missing $O(C^{2-\rho/3})$
points. Exclude all neighbours of those exceptions at cost
$O(C^{2-\rho/8})$. Thus every contact lies at a good label.
Apply the sampling proof of (2) with **covers** of size at most
six, $b=3$, $h=\lceil C^{1/6}\rceil$. This costs $O(C^{2-1/6})$
points. All remaining users have $c_{F_1}(x)>6$.

Exclude all banks, and points with more than $A=\lceil
C^{\epsilon/2}\rceil$ contacts on any bank. The cost is at most
$rC+rC^2/A$. For each $i>1$ greedily take users with
$c_{F_i}(x)\ne c_{F_1}(x)$, retaining independence and disjoint
contacts on these two sets. Each choice excludes at most
$1+C+2AC$ users. For any sublist $X$ the two prices add over
its users separately. Moreover
$$
 |c_{F_i}(X)-c_{F_1}(X)|\le d_{F_i}+H .
$$
Indeed insert $X$ optimally on one bank and use that enlarged
selection as $V$ against the other in (1), then reverse.
Each sign of the discrepancy therefore occurs at most
$d_{F_i}+H$ times. This is the comparison from
[SharedSavings](SharedSavings.md), with independence imposed
during extraction. Removing all discrepancies over all banks
costs $O(rAC^{2-\epsilon})$. Every remaining price exceeds six,
so a maximal packing has at least four blockers. We may take
$\sigma=\rho/8$. This proof needs link bipartitions only on
the first bank.

**One installation.** Set $a=\lceil C^{1-\sigma/3}\rceil$.
The [Ramsey growth bounds](RankLoss.md) give
$N=M(a)\gg C^{2-\sigma}$. We may additionally exclude any
$\lfloor N/4\rfloor$ vertices. For example choose
$m=\Theta(C/\log C)$ mutually anticomplete forbidden cliques
inside the common exterior by the packing and adjacency argument
of [ErasureTerminals §1](ErasureTerminals.md) and open them.
The extra opening costs $O(m)$. There is a template of more
than $N/2$ sites with independence at most $a$, paying for
everything. Any legal rows are allowed for (5). To retain the
earlier split, use [ErasureTerminals §3](ErasureTerminals.md)
with parameter $a$, since $m/a\gg\log m$. Its peeling leaves
more than $N/2$ sites, and its labels request at least $jm/(8a)$
anchors per independent $j$-set. Spend the row conflicts before
installation as there.

At maximum order there must thus be **one** selection $W$ of
size greater than $C-a$ passing the selected sites, concentrated
simultaneously as in (4) on all $r$ banks with
$|Z_i|=O(a)$. Each set $A_i(Z_i)$ has size $O(Ca)=o(n)$.
For each bank separately at least a constant times $C$
points of $W$ must belong to classes of size $\Omega(C/a)$
inside $W$. Count three chosen contacts per user and discard
classes smaller than $|W|/|Z_i|$. In fact at most
$|W|/3$ users lose all three contacts to discarded classes.
The same $W$ supplies the disjoint activated packages of
ErasureTerminals §2 for the indicated anchor rows.

## 5. One small seed in place of separate choices

There is a way to use the same owners across references and
even to dispense with the blocker choices on the seed. Keep
the four fixed blockers per user and bank. Write $B_i(x)$
for their union and $B_i(R)$ for the union over users in $R$.

For any subset $I$ of the reference indices, **every** safe
$W$ has a seed $R\subseteq W$ of size at most
$$
               \sum_{i\in I}\lfloor d_W+d_{F_i}+H\rfloor
$$
such that $W\subseteq\bigcap_{i\in I} A_i(B_i(R))$.
Start empty. If a user in $W$ fails membership on any bank
in $I$, add it to $R$ and charge one failing bank. Two of its
four blockers there avoid all previous seed contacts. The
owners charged to one bank therefore need at least two omissions
apiece on that bank. By (1) their count is at most $D_i$.
This proves termination and the bound.

In particular take $|I|=\lfloor C^{\sigma/12}\rfloor$. For the
split in §4, $|R|=O(C^{1-\sigma/4})$. Define the graph on users
joining distinct $x,y$ whenever $B_i(x)\cap B_i(y)$ is nonempty
for **any** $i\in I$. The seed dominates the whole trace,
and can be chosen so every later
seed point has two fresh blockers on its charged bank. A stronger
test works on the graph for **each bank separately**. For any
nonempty $W'\subseteq W$, use the single-bank greedy procedure on
$W'$ charging against $d_W$, since all owners still lie in $W$.
Each resulting seed dominates $W'$ and has size at most $D_i$.
In particular each bank graph restricted to $W$ has independence
number at most $D_i$. All but $O(C^{1-\sigma/8})$ points of
$W$ have at least $\lfloor C^{\sigma/8}\rfloor$ neighbours
in $W$ in **every** one of these bank graphs. Indeed in any one
graph the low-degree vertices number at most
$D_i\lceil C^{\sigma/8}\rceil$ by greedy independence. Sum
over $I$. These adjacencies express shared physical contacts,
without asserting edges between users in $G$.

## 6. Peeling individual blockers in all banks at once

There is a stronger test than peeling low-degree vertices in
those graphs. Fix a positive integer $t$. On any current set
of users call a blocker rare on bank $i$ if it meets $B_i(y)$
for fewer than $t$ **other** current users $y$. Discard one
user with two rare blockers in some bank, charge that bank,
and repeat to stability. Rarity persists under restriction.

At most $(2t-1)D_i$ members of $W$ can ever be charged to
bank $i$, even if we run on a superset of $W$. Indeed keep the
two chosen rare blockers for each charged member of $W$.
Join two such members when their chosen supports intersect.
In deletion order each has at most $2(t-1)$ later neighbours.
Reverse greedy colouring uses at most $2t-1$ colours. In any one
colour, all the chosen blockers are disjoint, so the owners cost
at least twice their number on $F_i$. Apply (1) with $V=W$.

For an independent $j$-set of sites put $D'_i=j-1+d_{F_i}+H$.
Run directly on $U_J$ or inside each common seed intersection
with seed size at most $\sum_{i\in I}D'_i$. A final size at most
$$
                   C-j-(2t-1)\sum_{i\in I}D'_i
$$
certifies that $J$ cannot give an excess. This test uses no
enumeration of paths, projections or safe selections when
run directly on $U_J$. It is enough to pass for every $J$.

In fact run the same process **inside a failed selection** $W$.
For the displayed $I$ and $t=\lfloor C^{\sigma/8}\rfloor$ the
total loss is $O(C^{1-\sigma/8})$. A single safe remainder of
size $C-O(C^{1-\sigma/8})$ therefore has at least **three of
each user's four disjoint blockers** each meeting the lists of
at least $t$ other users of that remainder, on **every** bank in
$I$. At least one endpoint of each such blocker has at least
$t/2$ other users. This same remainder lies in a common seed
intersection of order $O(C^{2-\sigma/4})$ by (4) and §5.
It survives peeling on any superset since all its required
contacts are internal to it. Its users need not all occur on
the alternating paths of a particular matching.

This conclusion survives every further veto within the stated
budget. Thus for fixed rows restricted after veto one cannot
hit all qualifying intersections cheaply, even when only the
intersections supporting a passing selection are counted. If the
upper bound (1) fails, the alternative is an actual net payment
above $H$. Neither that payment nor the simultaneous concentration
is yet a contradiction. The unknown is an upper bound on the
common cost of breaking these concentrated selections.
[Finite checks](common_concentration.py) cover the elementary
claims. This is a paper argument.
