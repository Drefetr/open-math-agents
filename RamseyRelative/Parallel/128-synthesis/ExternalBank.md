# Disjoint near-maxima with all internal edges supported outside their union

The records in [BalancedBlockers](BalancedBlockers.md) could come
from different selections, one per record. Here we first build a
bank of disjoint large selections. **Every edge inside any bank
member has a tip outside the entire bank.** We then find many bases
in this bank with linearly many disjoint conflicts per comparison
against many other members, even after the labels to test have
been chosen adversarially.

All arguments use the original graph at the least failure and
classical triangle-free Ramsey growth only. There is no assumption
on the distribution of the blocker loads.

## 1. The reserve theorem

Write $G$ for a four-clique-free graph of safe rank $C$ at the
least failure, $n>M(C)$, $B_i=n-M(C-i)$. Here $M(a)$ is the
largest triangle-free order at independence at most $a$. Safety
excludes triangles and edges without a common neighbour (tip)
in the specified host. Use $n=\Theta(C^2/\log C)$ as in
[BalancedBlockers §1](BalancedBlockers.md).

Fix $0<\epsilon<1/4$, $d=\lfloor\epsilon C\rfloor$.
For sufficiently small fixed $\rho>0$ depending on $\epsilon$,
put
$$
 \delta=\rho/(32\log(1/\rho)),\qquad q=\lfloor C^\delta\rfloor .
$$
Even after any common veto of at most $\rho n$ vertices, there
are disjoint sets $T_1,\ldots,T_q$ of size $C-d$ and a set $R$
of at most $3\rho n$ other vertices, all avoiding the veto,
such that every $T_i$ is intrinsically safe in $G[R\cup T_i]$.
Consequently **any subsets of the members remain individually
safe after any further deletions avoiding them and $R$**.
No safety of their union is asserted.

The size of the reserve can be made an arbitrarily small fixed
fraction of the original order, at the expense of the exponent.
Simply deleting previous selections, as in
[AssignedBases](AssignedBases.md), protects later selections
from earlier deletions. The reverse direction requires controlling
which witnesses the later selections consume.

## 2. Two temporary deletions

We give finite bounds to show where the Ramsey budget enters.
Use any integer $k\ge1$, $0<\rho<1/2$, and set
$$
 h=\left\lceil(C+2)\log(n+1)\rho^{-k}\right\rceil,\qquad
 m=q C^2,\qquad L=\rho n+m\exp(-\rho k/2).
$$

**Probe for short lists.** In any current induced graph $H$,
there is a probe $Q$ of at most $2\rho n$ points with this
property. For every intrinsic safe $T$ of size at most $C$ in
$H-Q$, the tip lists in **$H$** of the edges in $T$ having at
most $k$ tips admit a common transversal of order at most $kh$.
Each such list is nonempty and disjoint from $T$.

Indeed sample the probe at rate $\rho$. For each possible $T$
with $h$ pairwise disjoint nonempty short lists, fix one such
family before sampling. The probability none of its lists is
entirely in the probe is at most $\exp(-h\rho^k)$. There are at
most $(n+1)^C$ sets to test, by encoding an ordered list padded
with blanks. Thus failure probability is at most $(n+1)^{-2}$.
A probe exceeding the size bound has probability at most $1/2$.
An intrinsic survivor cannot have lost a whole tip list.
The union of a maximal disjoint family now suffices.

**Temporary protection of long lists.** For any family of at
most $m$ sets of size at least $k/2$, one set of size at most
$L$ meets all of them. Sample at rate $\rho$ and add one point
per missed set. The expected total cost is at most $L$.
This set can be chosen anew at every stage. Permanently paying
for a fresh full transversal at each stage would not give the
claimed polynomial number of selections.

## 3. Reusing the protection budget

First remove the common veto. Maintain disjoint previously
chosen members and a permanent reserve $P$ outside them. For
every internal edge previously seen, either a tip is in $P$,
or we track its original list at birth of size $s>k$. In the
second case more than half the list is still outside all bank
members. The birth host excludes earlier members and $P$.
Discard a tracked list as soon as it meets $P$.

For the next selection take the following steps.

1. Give each point outside the bank weight $1/s$ for each
   tracked birth list containing it, adding contributions.
   Total weight is at most $m$. Temporarily exclude all points
   of weight greater than $m/(\rho n)$, at cost at most $\rho n$.
2. Temporarily exclude a transversal of size at most $L$ of
   the surviving portions of the tracked lists. They have size
   greater than $k/2$. This prevents a new selection from taking
   a whole remaining list in one step.
3. In the graph $H$ excluding the veto, previous members, $P$
   and these temporary exclusions, take the short-list probe.
   Choose an intrinsic $(C-d)$-set in $H-Q$. If none exists,
   the actual deletion has reduced the cap by at least $d+1$.
   Use $H$ as the birth host for this new member.
4. Restore the temporary exclusions and probe. Permanently
   reserve the short-list transversal from §2 for the new
   member, and track its longer lists. For every earlier
   unprotected list now down to at most half its birth size,
   reserve one surviving point. Such a point exists by step 2.
   All permanent reservations avoid every member chosen so far.

The total weight consumed by a new member on tracked lists is
at most $Cm/(\rho n)$. Every earlier list reaching half has
consumed at least $1/2$ over its life. Hence over all stages
the permanent reserve has size at most
$$
                  P_* = qkh+2qCm/(\rho n).                        \tag{1}
$$
This counts simultaneous uses of a consumed vertex in different
lists. It does not charge any list for losses before its birth.
A sufficient finite budget, including the original veto, is
$$
              4\rho n+qC+P_*+L < B_{d+1}.                          \tag{2}
$$
Indeed the four units cover the veto, heavy points and probe.
Apply smaller-cap comparison at step 3. At the end take one
last transversal of the remaining long lists and add it to $P$.
This gives $|R|\le P_*+L$. No further order test is needed.

**Scales.** Choose $8\rho n<B_{d+1}$ with $\rho$ fixed and
small, possible since $B_{d+1}\ge M(d+1)+1$. Set
$k=\lfloor\log C/(4\log(1/\rho))\rfloor$. Then
$h=O(C^{5/4}\log C)$ and $P_*=o(n)$, since the second term in
(1) is $O_\rho(q^2 C\log C)$. Also
$m\exp(-\rho k/2)=O_\rho(C^{2-3\delta})=o(n)$.
This proves (2) and the reserve bound.

A vanishing relative deficit is possible as well. With
$\ell=\log C$, take $d=\lfloor C/\ell^{1/4}\rfloor$,
$\rho=c/\sqrt\ell$ for a small fixed $c>0$, and the same
formulas for $k,\delta,q$. Now $B_{d+1}=\Omega(n/\sqrt\ell)$,
$q=\exp(\Theta(\sqrt\ell/\log\ell))$, and
$qC+P_*+m\exp(-\rho k/2)=o(\rho n)$ by the same bounds.
This gives a superpolylogarithmic bank with $|R|=o(n)$.

## 4. One bank against adversarial label sets

Use any bank as above. For $X\subseteq T_i$ and $j\ne i$,
call a conflict outgoing from $X$ to $T_j$ if it is an
originally bare crossing edge or a triangle with two points
in $X$ and one in $T_j$. Use the maximum number of
vertex-disjoint such conflicts. Every triangle so counted has
a **second** tip of its internal edge in $R$. These extra tips
may repeat. The conflicts themselves need no extra tip to
prevent the simultaneous return of their labels.

Take integers $a\le C-d$ and $k_0>0$ with
$$
                         2a-C>6(k_0-1).                           \tag{3}
$$
For any integer $l\ge0$, all but at most $2l+1$ members
have the following property. For **every** $a$-subset $X$
of that member there are at least $l+1$ other members each
receiving $k_0$ vertex-disjoint outgoing conflicts from $X$.

Indeed for each bad member fix a witnessing $X_i$. On the
bad indices draw the arc $i\to j$ if $X_i$ sends $k_0$
disjoint conflicts to $T_j$. Each pair has at least one arc.
Otherwise in $X_i\cup X_j$ take a maximal disjoint outgoing
family in each direction separately. Their vertices together
cover all conflicts, since each side is safe and every crossing
triangle has a repeated side. Removing at most $6(k_0-1)$
points leaves an originally safe excess by (3). Counting arcs
gives the result.

For instance take $a=\lceil 2C/3\rceil$,
$k_0=\lfloor C/20\rfloor$, $l=\lfloor q/4\rfloor$.
For each good base and each such $X$, even deleting
$(l+1)k_0/4$ points elsewhere in the bank leaves at least
half of these columns with at least $k_0/2$ disjoint
conflicts apiece. Each point destroys at most one of the
chosen conflicts across columns since the base is protected.
Every surviving column is still intrinsic with the same $R$.
If a large surviving selection is required, discard columns
that lost more than $k_0/2$ vertices instead, obtaining the
same count and size at least $C-d-k_0/2$.

## 5. Concentration cannot be confined to a few labels

Fix a good base and use the constants just given. Work first
without further deletions. Choose $l+1$ distinct columns
successively. Each time take $a$ labels of smallest previous
usage, use an unused qualifying column, and mark every label
of its $k_0$ disjoint conflicts. The column exists because the
test applies to the current subset. The maximum final usage
is at most
$$
                   1+\frac{2k_0(l+1)}{C-d-a+1}.
$$
Indeed before an increment at least $C-d-a+1$ labels have
usage at least that of the chosen label, and there have been
at most $2k_0(l+1)$ increments. There are at least
$k_0(l+1)$ increments in total. Thus $\Omega(C)$ distinct
labels each occur in $\Omega(q)$ different columns, by
discarding labels used less than $k_0(l+1)/(2C)$ times.
The same proof works with one nominated endpoint per triangle
instead of both, for any advance nomination. The exterior
points used are all distinct. The matched points of a column
occur together in its single fixed selection.

This differs from [BalancedBlockers](BalancedBlockers.md) in
two respects. There is a small common list of actual selections,
and there are no one-label diamonds requiring a spare tip
in order to count an outgoing charge. The base is chosen from
the bank and each triangle still needs its companion label.
A flat distribution of the earlier loads does not evade this
test. The result permits both bare contacts and triangles, including
triangles whose reserve tips are heavily reused. We do not
yet know how to convert every such bank into an affordable
deletion. No independence preprint is needed.

[Checks](external_bank.py) exercise the changing lists, temporary
and permanent reservations, the two orientations and the common
selection assertions on local controls.
