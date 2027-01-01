# What still conflicts after a shared omission?

In [TwoSidedPrices](TwoSidedPrices.md) the edges creating chromatic
pressure could be harmless to a simultaneous insertion. If two
users agree to omit a common tip, their edge is supported and that
tip itself is gone. Here we charge only possible **other** tips and
actual triangles among the users. We orient first. A costly tip on
either comparison side can be dropped **after completion**, even
when many records point to it. This costs one, with no need to
recompute the records.

## 1. A core of actual triangles

Use the common nominations of [TwoSidedPrices §1](TwoSidedPrices.md)
in one four-clique-free graph $G$ of safe rank $C$. Original safety
excludes triangles and bare edges. Fix a maximum $R$ and disjoint
safe $T$ of deficit $d=C-|T|$. Put
$$
 H_T=\max_{Y\subseteq T}\{p_R(Y)-|Y|-d\},
$$
where $p_R(Y)$ is the fewest omissions from $R$ to admit $Y$.
Keep the original cleaning $Z$, ordinary omissions $U_x,D_x$ on
$R-Z,T$, paid points $P_x$ on $R-Z$, and actual records of
[HybridCompletion §1](HybridCompletion.md#1-the-common-bill).
Each exterior user prescribes a partial word on disputed nominations
$rt$: one value for ordinarily omitting $r$, the other for ordinarily
omitting $t$. Drop one-sided coordinates. No user can prescribe
both values on one bit, and all users prescribing the same value
there are neighbours of the corresponding endpoint.

Write $l=\log C$, $t=\log l$, $g=l/t$. Let the pool have
$b=\Theta(C^2/l)$ users, with total word length $o(bl)$ and
$\sum |P_x|=o(bg)$. This includes the $O(bg)$ incidence regime of
the previous core. Suppose $H_T+d=o(C/t)$. The assertion is
asymptotic for such sequences. No assumption about the distribution
of agreements on edges is needed.

Fix an integer $a\ge1$ and $0<\delta<1$. Call an original user
edge heavy if the words are compatible and agree at more than $a$
coordinates. Write
$$
            O_x=Z\cup U_x\cup D_x\cup P_x.
$$
For each $z\in (R-Z)\cup T$ form a list $L_z$ of users adjacent to
$z$ with $z\notin O_x$. The following simultaneous structure exists
for sufficiently large $C$.

* At least $b/2$ users survive. Restrict each $L_z$ further to some
  of these users, possibly none. Each nonempty restricted list
  has minimum degree at least $C^{1-\delta}$ **on heavy edges**.
* Every surviving user belongs to at least $g/4$ such lists or
  lies in at least $C^{2-\delta}$ triangles of surviving users
  with **all three edges heavy**.
* Optionally, if the total initial list size is at most $Kbg$,
  for fixed $K\ge1$, require also that each remaining list have
  chromatic number greater than $\lfloor l^{1/(16K)}\rfloor$
  in the original user graph. It suffices to count list members
  incident to some heavy edge in that list.

The first two conclusions require no budget on the number of
unomitted contacts. All constants $a,\delta$ work separately, so
by a slow diagonal choice one can take $a\to\infty$ and
$\delta\to0$. In particular, if each user has fewer than $g/4$
potential remaining tips on heavy edges, resistance forces
$\Omega(b C^{2-\delta})$ actual all-heavy triangles. If the user
pool has $o(b C^{2-\delta})$ such triangles,
the list alternative holds for all but $o(b)$ survivors.

For a heavy edge in a list there is an actual triangle with $z$
plus every shared omitted tip gives another triangle. The latter
tips are nonadjacent to $z$ by four-clique exclusion. On an
all-heavy triangle the three sets of shared coordinates are
pairwise disjoint, since all three users cannot see one endpoint.
Distinct coordinates may refer to the same omitted point.
A listed $z$ is a potential remaining tip. The theorem does not
claim that it survives every completion.

## 2. Removing a tip after completion

For a set $X$ of pairwise word-compatible users take
$Y=T-\bigcup_X D_x$ and complete with a largest $A\subseteq R$
safe with $Y$. With $U=\bigcup_X U_x$, the original records imply
$|A\cap U|\le d$ exactly as in HybridCompletion. In detail,
a blocker on $T$ for a point of $A\cap U$ would have a recorded
example wholly in $Y$, and a triangle on two such points with a
point of $T-Y$ would put its recorded common point in $U$.
Thus $(A\cap U)\cup T$ is safe. This argument does not use
independence of $X$.

Allow a common list $Q$ of authorized points containing all
$P_x$ of $X$, and a further list $B$ of tips on either side.
If $X$ avoids user triangles, bare user edges and every edge
inside any $L_z$ for $z\notin B$, then
$$
                 |X|\le H_T+2d+|Z|+|Q|+|B|.                       \tag{1}
$$
Indeed remove $Z,U,Q$ from $A$, then $B$ from the two surviving
sides together and insert $X$. Single-user conflicts were covered
locally, a surviving triangle with two users would use a forbidden
list edge, and the other conflicts are excluded. Counting gives
(1). In particular removing a $T$ point from the final set
does not alter $Y$ in the comparison that was just priced.

## 3. Peeling and a single trial

Trim $o(b)$ users so that word lengths are uniformly $o(l)$ and
paid lists uniformly $o(g)$, possible by the two little-oh assumptions.
Restrict the lists to these users. Repeatedly perform any available
operation.

1. Drop an occurrence in a list with fewer than $C^{1-\delta}$
   remaining heavy neighbours there. Charge those heavy edges
   to a sparse list of pairs.
2. In the optional version retire a list when its current original
   induced graph is $k$-colourable, $k=\lfloor l^{1/(16K)}\rfloor$.
   Keep its colouring.
3. Remove a user with fewer than $g/4$ live occurrences and fewer
   than $C^{2-\delta}$ current all-heavy triangles. Mark each of
   its live occurrences as hard.

The process is finite. We also trim users
with more than $K' l$ initial list memberships for a sufficiently
large constant $K'$ before peeling: there are at most $2C^2$
memberships by degree, so take the extra loss below $b/12$.
In the optional version trim instead at $12Kg$, losing at most
$b/12$ (first discard isolated occurrences as allowed in §1).
If fewer than $b/2$ survive, take the pool of rule 3 removals.
These preliminary trims still give its order $b'\ge b/3$.

On the removed pool the sparse list has $O(bl C^{1-\delta})$
pairs. There are at most $b C^{2-\delta}$ all-heavy triangles
by charging the first removed vertex. In each list use its hard
members and any members still present at retirement, called easy.
These latter members inherit a proper colouring. Without retirement
there are only hard members. Thus every heavy edge in a list is
sparse, has a hard end, or joins two easy members. Indeed for
edges with no hard end charge the first rule 1 drop, if any.
An edge from an early hard removal to a later drop need not be
sparse. It is essential below to separate hard members from
**all** other list members.

## 4. Control pairs and triangles together

Give all disputed coordinates independent fair bits. Start a user
of word length $m$ at weight $2^m$ on agreement, zero otherwise.
Mean weight is one and expected total $\sum w\log w$ is $o(bl)$.
For compatible edges the expected product is two to the number
of shared bits, zero for incompatible edges. Hence all nonheavy
edges together have expected potential $O_a(bC)$ by maximum
degree. A bare user edge cannot be heavy. Every individual pair
or triple product has expectation at most $C^{o(1)}$ by the trim.

Start a graph of controlled pairs with all nonheavy edges and
the sparse pairs. Keep also a list of all-heavy user triangles
not already covered by a controlled edge. Expected pair potential
is $O_a(bC)$ and expected triple potential is at most
$b C^{2-\delta+o(1)}$. Potential always means the sum of products
of current weights.

First process paid points by the lottery of
[TwoSidedPrices §3](TwoSidedPrices.md#3-from-the-mean-budget-to-one-completion)
with $r=t^2,L=Ct^2,s=\lceil lt^4\rceil$. At mass $W$ authorize
with probability $q=\max(1/r,\min(1,W/L))$. At one leave weights
unchanged. Otherwise peel open neighbourhoods of weight above
$W/s$ inside the group as independent classes. On authorization
keep the remainder with probability $1/2$ or each of at most $s$
classes with probability $1/(2s)$, allowing empty outcomes.
Zero unselected members and rescale retained weights by inverse
joint probability. Nonmembers are unchanged. This preserves
conditional means. Expected pair potential increases by at most
$LW/s$ per step since only the remainder can contribute internal
edges. Expected authorizations cost at most $C/r+\sum |P_x|/L
=o(C/t)$ and the expected entropy increase is at most
$\log(2rs)\sum|P_x|=o(bl)$. Each triangle meets the group in
at most two vertices. With two, the product can inflate in
conditional expectation by at most $2t^2$ since they are adjacent.
There are uniformly $o(g)$ such steps per triangle, so the total
triple bound retains its $C^{o(1)}$ allowance.

For each retired list sample a uniform colour of its easy group
and multiply retained weights there by $k$ (use empty colours
if needed). Zero other easy members there. The groups are
properly coloured in the original graph, so expected edge and
triangle products cannot increase. Expected entropy increases by
at most $Kbg\log k\le bl/16$. There are no such steps in the
unrestricted version.

Finally process each list with hard members once. Use its entire
initial membership on the removed pool, including rule 1 drops
(but not isolated occurrences discarded before peeling).
Let $W$ be the current weight of its hard members.

* If $W>L$, add $z$ to $B$ and change nothing.
* Otherwise add **all original edges between hard members** to
  the controlled graph and remove every triple containing one
  of these edges from the triple list. With probability $1-1/l$
  retain the nonhard members alone, rescaled by $1/(1-1/l)$.
  With probability $1/l$ retain only from the hard members, by
  the same half-remainder and independent-class lottery at
  threshold $W/s$ as above. Rescale by inverse joint probability.
  In both branches zero the unselected list members and leave
  nonmembers unchanged.

These are conditional mean-preserving steps. The high-load tips
cost in expectation at most $bg/(4L)=o(C/t)$. For nonpaid tips
no hard-to-nonhard edge survives. Expected entropy increases by
at most
$$
      (b'g/4)\log(2ls)+O(b)\le (1/2+o(1))b'l.
$$
Indeed the hard multiplier is at most $2ls$ and the nonhard
log multiplier is $O(1/l)$. The total initial memberships are
$O(bl)$.

**Why the new edges are affordable.** At a low-load step the
entire hard internal potential after the draw costs in conditional
expectation at most $lW^2/s\le lLW/s$. This includes old and new
edges. All other controlled pairs keep their old expectation or
are bounded by the old product times $(1-1/l)^{-1}$ on two
nonhard members. For every remaining triple the same bound holds:
it meets at most two list members, and if both are hard the
triple was just taken off the list. This last removal avoids
a factor of order $l$ at each hard occurrence.

For a formal summation, discount each product at any time by
multiplying it by $(1-1/l)^j$, where $j$ counts already processed
lists containing at least two of its vertices, including skipped
lists. These discounts are bounded below by a positive constant
by the preliminary $O(l)$ membership trim. The discounted expected
triple potential never increases. The discounted expected pair
potential increases by at most $lL\,\mathbb E W/s$ per list, summing
to $O(bC)$ since $\sum\mathbb E W\le bg/4$. Thus the two final
expected bounds are $O_a(bC)$ and $bC^{2-\delta+o(1)}$.

## 5. The contradiction

Total expected weight is $b'$. The hard cost is measured on the
removed pool, and the colouring cost is at most $bl/16$.
With $b'\ge b/3$, total expected entropy is at most $(11/16+o(1))b'l$.

Put $\gamma=\min(\delta/3,1/8)$ and $M=C^{1-\gamma}$.
Zero weights above $M$. As $w\log w\ge-1/e$, expected retained
mass is $\Omega(b')$. Sample independently given these weights
with probabilities $w/M$. Keep the sampled controlled edges
and project each remaining sampled triple to any one of its
edges. Expected order is $\Theta(b/M)$, and expected edge count
is at most
$$
           O_a(bC/M^2)+b C^{2-\delta+o(1)}/M^3=O_a(bC/M^2).
$$
An independent set in this graph satisfies (1). The sampled users
agree, all their payments were authorized, and bare edges and
triangles are covered. On any unpaid list every heavy pair was
controlled or cannot survive by the colour or hard-versus-nonhard
step. Notice that a skipped high-load list is handled by the
actual omission of its tip, not by assuming its internal edges
were controlled.

Use the final comparison of [AgreementGroups §2](AgreementGroups.md)
with the projected graph, a subgraph of $G$. Explicitly let
$A_*=\max(\lceil\sqrt C\rceil,\min(C,H_T+2d+|Z|+|Q|+|B|))$.
For order $V\ge C^{1+\gamma/2}$, [MixedConflicts §1](MixedConflicts.md)
for pairs implies edge count times $A_*$ is
$\Omega_\gamma((l/t)V^2)$. Cauchy and the expected order bound
give $\mathbb E A_*=\Omega(C/t)$, contrary to $|Z|\le4(H_T+d)$
and the two expected deletion bounds. This proves §1 without an
external independence estimate.

This is a structural obstruction for fixed records. It leaves
open the existence of records in the required budgets, the
exclusion of the simultaneous lists and triangles, and the
conversion of a comparative payment into order. See
[finite checks](tip_conflicts.py).
