# Paying for simultaneous splits while keeping common neighbours

The target here is **order at unchanged cap**. In the small-seed
alternative of [PacketOwners §6](PacketOwners.md), the additive
deficits can buy sites without joining the anchor to any label.
This loses the ordinary site per representative but can save an
entire common deletion. The construction also accepts simultaneous
exchanges before decoding. No order credit is assigned to a
comparative payment.

The result gives a funded cut criterion in the maximum-order
graph. In §4 a family with the packet scales and an optimizing
singleton seed gains linearly many vertices, although the
common-neighbour bill defeats the earlier anchored construction.
A second wiring with exactly the same deficits blocks even the
new direct row test. A simultaneous return still pays for it.
The families are controls, not first failures.

## 1. Installation and exact bill

Use a four-clique-free graph of order $n$ and safe cap $C$.
Safety excludes the original bare edges and triangles. Fix a
nonempty safe $Y$ and independent labels $P$ anticomplete and
external to $Y$. Suppose every original safe set through
$Y\cup B$, $B\subseteq P$, has size at most
$$
          C-a-c\,1_{B\ne\varnothing}-\sum_{i\in B}h_i .            \tag{1}
$$
Take nonnegative integer allowances. PacketOwners gives
$a=\delta(Y)$, $c=0$, $h_i=q$ in its small-seed branch. A
positive common allowance $c$ needs separate evidence.

Pay **one** deletion $D$ outside $Y\cup P$. Retain all surviving
old edges. Use $a$ seed sites and, for each active label $i$,
a set $I_i\subseteq\{0,\ldots,h_i\}$ of **distinct** splits with
$1\le |I_i|\le h_i$. Add one site per split. All sites are mutually
nonadjacent. A site sees a row of surviving old vertices outside
$Y\cup P$. Each row must be originally safe. This prevents new
four-cliques and new tips on surviving originally bare edges.
There are no new edges between old vertices.

Write $L=N(Y)-Y$ and $V_i=N(i)$. In $L$ call the bare neighbours
of seed points and the external tips of internal seed edges
required isolates. In $V_i$ require isolation of the bare
neighbours of $i$. For the direct test use the following rows.

* A seed site sees $L-D$ with the required isolates isolated.
* A site at $(i,j)$ sees all of $L-D$ except at most $c+j$
  points, and all of $V_i-D$ except at most $h_i-j$ points.
  Required isolates in either neighbourhood that are retained
  must be isolated in the entire row.

Common points can occur in the row **once**, fulfilling both
requests. Missing points can count on both sides. Overlaps of
different labels' neighbourhoods are allowed.

The output has cap at most $C$ and order
$$
                  n+a+\sum_i |I_i|-|D| .                           \tag{2}
$$
In particular a strictly positive increment contradicts
[maximum order](DistanceRecovery.md). At order equality in the
minimum-mark tie-break there is also a direct strict test. If $e_0$
original marked edges meet $D$, and $z(S)$ counts nonisolated
vertices in the installed row of a site $S$, then
$\sum_S z(S)<e_0$ gives strict mark descent. Indeed no originally
bare old edge gains a tip, and exactly the contacts to nonisolated
points of each row are new marked edges. The sites are independent.
Equality of orders by itself gives no contradiction.

**Proof.** Take a safe output selection and its old part $T$.
The old part is originally safe. With no sites we are done.
Let $B$ be the represented labels. If empty, any selected seed
site permits adding all missing seed points. A selected old
pair on an edge of the row would form a triangle with the site.
A required isolate cannot be selected because its site contact
is bare. This covers every old obstruction to restoring $Y$.
Equation (1) pays for the seed sites.

Otherwise let $l_i,r_i,s_i$ be the smallest and largest selected
splits and their count for $i\in B$, and $d_i=h_i-s_i\ge0$.
If $i$ is absent, use its last site to clear the label at cost
at most $h_i-r_i$ deletions from $T$. If present it costs zero.
If some seed point is missing, clear the seed with a first site
at cost at most $c+\min l_i$ over $B$; otherwise pay zero.
The row argument above works after dropping the missing row
contacts. All deletions are taken in union. The requested sets
have no mixed forbidden clique because the labels are independent
and anticomplete to $Y$.

For each missing label the restoration of that label credits one
point. Its net cost is at most
$$
                  h_i-r_i-1\le d_i-l_i .
$$
A present label costs zero, at most $d_i$. If any label is
missing, one of the saved $l_i$ covers the minimum split charge.
If all are present but the seed is incomplete, then
$l_i\le d_i+1$ for every $i$, and restoring at least one seed
point pays the extra one. With both seed and labels present
there is no cost at all. Consequently the net old loss is at
most $c+\sum_{i\in B}d_i$. Apply (1) to pay for all selected
sites. This explains the limit of $h_i$ sites even when all
$h_i+1$ split positions are available.

## 2. One joint cut, with a common part left in place

Here is a useful sufficient cut in an actual maximum-order graph.
Set $c=0$. After a preliminary deletion $K$ assume $L-K$ passes
the seed row test. For each active label suppose
$A_i=(L\cap V_i)-K$ is isolated in the surviving union of its
two neighbourhoods. This is automatic for singleton pivots in
triangle-free graphs. The union may have many other conflicts.

On the two **exclusive** shores of each union project every bare
edge, triangle and edge violating required isolation to one
crossing edge it contains, obtaining $F_i$. This is possible
since neither individual row fails and common points are isolated.
For each $i$ suppress any subgraph $Q_i$ of $F_i$ having covers
of at most $j$ left and $h_i-j$ right points for every
$j=0,\ldots,h_i$. Take a vertex cover $D'$ of the union of the
remaining physical edges. All edges go from $L-K$ to its exterior,
so the minimum cost is the bipartite matching number $\nu$.
A suppressed edge may also occur unsuppressed for another label.

Use $D=K\cup D'$ and take any $h_i$ split positions at each
positive quota. Each row keeps its surviving common part and
drops the cover of its suppressed graph for that position.
By (2), at maximum order,
$$
       \boxed{a+\sum_i h_i\le |K|+
           \nu\left(\bigcup_i(E(F_i)-E(Q_i))\right).}              \tag{3}
$$
If it fails the displayed difference is an actual order gain.
No payment for common neighbours or for shared deletion vertices
is hidden in this formula. The test is over all active sublists,
projections and suppressions. With $K=\varnothing$ and one label
of quota $h>0$, **at least $2h$ exclusive crossing edges** are
necessary. If fewer, suppress any $\min(h,|E(F_i)|)$ edges.
They admit every split by assigning edges to the two shores and
taking the assigned endpoints. Fewer than $h$ edges remain.

This differs from the anchored [SplitCompletion §5](SplitCompletion.md).
When the common part alone costs more than the total quota, that
test may give no exclusive-edge information at all.

## 3. How exchanges can fund the same sites

It suffices that for each output selection using sites one can
first exchange $T$ for an originally safe $T'$ of at least its
size with the same intersection with $Y\cup P$. For each selected
site, require $T'$ to miss the required isolates and contain no
edge on the **promised** contacts for that site, namely the parts
of the two neighbourhoods claimed within the omission budgets
of §1. These promises may extend beyond the installed row. Use
only surviving contacts for the promises and take $T'$ outside
$D$. The installed rows must still be originally safe. The proof
of (2) now runs on this one $T'$ using the promised sets. Choices
of exchanges separately for each site would not suffice.

For example, one can omit contacts in a set $F$ from the installed
rows if every selected member of $F$ can simultaneously be replaced
by a distinct private leaf on a surviving bare edge, outside all
promises, rows and pivots. Those leaves are absent when needed.
All promised contacts outside $F$ must still pass the direct
row tests, including isolation in the installed row. This is a
simple equal-size return, in the spirit of [TipExchanges](TipExchanges.md).

## 4. A funded conversion and a control with identical prices

Let $m\ge3,r\ge3$ and take independent labels $x_1,\ldots,x_m$,
each with a private leaf. There are $r$ independent edges
$u_{ij}v_{ij}$ per group $i$, $1\le j\le r$. Join $x_i$ to all
$u_{ij}$ of its own group and all $v_{pj}$ of groups $p\ne i$.
Add $g=(r+2)m$ independent common neighbours of all labels,
each with its own leaf. Finally add $4r$ private pairs of points
$A_{ij},B_{ij}$ per group, each point having its own leaf.
In the first graph these last points have only their leaf edges.
In the second graph add the edges $A_{ij}B_{ij}$, join $A_{ij}$
to $x_i$, and $B_{ij}$ to all labels except $x_i$. No other
edges are present. Both graphs are triangle-free.

The cap is $C=m+rm+g+8rm$ by the perfect matching of leaf edges
and the $uv$ edges. Every vertex lies in a maximum. With no
labels use their leaves and choose freely on the $uv$ edges,
choosing leaves in the extra pairs. A single extra point or
common neighbour may replace its leaf. With one label choose
the unblocked end of every $uv$ edge. With two or more labels
precisely the represented groups have both ends blocked. Hence
for any nonempty label set $S$ the exact conditional deficit is
$$
           \delta(S)=0\quad(|S|=1),\qquad
           \delta(S)=r|S|\quad(|S|\ge2).
$$
Use a prescribed maximum of label leaves, all $u$ points, common
neighbours and extra leaves. On it every nonempty $S$ has omission
price $g+(r+1)|S|$ in both graphs. Reserve the $r$ own-group
blockers, the private leaf and a disjoint allocation of $r$
common neighbours per label. This gives $2r+1$ disjoint blockers
per owner, disjoint across owners. For $q=r$ every optimizer
of $q|S|-\delta(S)$ among nonempty sets is a singleton. With
$r$ of order $\log m/\log\log m$ the owner count and quotas have
the [PacketOwners](PacketOwners.md) scales and the total remaining
quota is linear. These facts use no independence preprint.

Choose any optimizing seed $x_o$. No positive gain from the
anchored simultaneous split formula on this pool is possible.
Activating even one other label requires deleting all $g$ common
neighbours there. For an active set $I$, after any preliminary
deletion avoiding the labels the conditional deficit through the
seed and $I$ increases by at most the number deleted **outside**
the common neighbours. Indeed take the displayed optimum using
all their leaves and discard its deleted points. Even crediting
one ordinary site per active label gives at most
$r(1+|I|)+|I|$ sites plus those other deletions, strictly below
the cost of deleting the common neighbours and those other points.
With no active label, seed-only sites cannot beat deletion cost
by the same argument.

**Actual gain using just the packet quotas.** Take $a=c=0$ and
$h_i=q=r$ for every other label. Delete the $r$ points $u_{oj}$
once for the whole pool. For each split $j=0,\ldots,r-1$ omit
the first $j$ contacts in group $i$ from the surviving seed
neighbourhood. Keep all label contacts in the seed group,
and omit from the label neighbourhood just the last $r-j$ contacts
in group $i$. Take the union of what remains. The only possible
crossing edges among bit endpoints are in groups $o,i$, and
these omissions hit all of them. Common neighbours, common bit
contacts and the two private label leaves are retained. In the
first graph this is an independent row. The construction gains
**$r(m-2)$ vertices net** at cap $C$. With the extra information
from the exact profile one can instead put $c=r$, keep all old
vertices and use exactly the same rows, charging the $r$ omitted
seed contacts to $c$. The gain rises to $r(m-1)$.

In the second graph the direct test in §1 fails even with $c=r$
and $h_i=r$. For each active $i$, its own group has $4r$
disjoint crossing edges on the extra pairs. A row must omit an
endpoint of each. The two omission budgets total at most $2r$, forcing
at least $2r$ permanent deletions in this group alone. The groups
are disjoint, so sharing deletions across labels cannot fund
$r$ sites apiece. Yet §3 applies with all extra points as $F$.
Install precisely the first graph's rows, omitting all of $F$.
Replace every selected extra point by its leaf in one operation.
Both gains follow, including $r(m-2)$ with just the packet quotas.
Thus a single simultaneous return overcomes the direct cut obstruction.

## 5. Order scale and limit

For any fixed $0<\eta<1$, the same separation and linear gains
hold on an infinite family of order at least $(1-\eta)M(C)$.
The constants in the linear gains may depend on $\eta$.

Choose $\gamma>0$ with $(1+\gamma)^2<1/(1-\eta)$.
There are arbitrarily large integers $t$ with
$$
      M(\lfloor(1+\gamma)t\rfloor)\le M(t)/(1-\eta).
$$
Otherwise iterating the reverse strict inequality contradicts
$M(t)=O(t^2)$, which follows from the degree bound $t$ in a
triangle-free graph of independence number $t$ and greedy colouring.
For these $t$ take $r=\lceil\log t/\log\log t\rceil$ and
$m=\lfloor\gamma t/(10r+3)\rfloor$. The control cap
$c_0=(10r+3)m$ is at most $\gamma t$ and asymptotic to it.
Add a disjoint triangle-free Ramsey extremizer at cap $t$,
extending the prescribed maximum by a maximum independent set
there. The cap is now $C=t+c_0$, the order is $M(t)+2c_0$,
and all conditional deficits, prices and calculations on the
labels are unchanged. The site gains are still linear in $C$.

The gap to first failure is essential. Deleting the whole control
costs $2c_0<M(C)-M(C-c_0)$ by disjoint union with a five-cycle
and $c_0-2$ edges. In the padded graph this leaves **exactly**
$M(C-c_0)$ vertices, not a smaller-cap counterexample. The same
separated component in a first failure would immediately pay for
descent. Thus even the close order ratio does not simulate the
strict comparison.

The controls have redundant edges and no marked
edges. They cannot be maximum-order first failures. In particular
private leaves are a way to verify the decoder here, not an
assumption about the extremal graph. The density obstruction (3)
uses only the original first-failure hypotheses when its stated
row conditions hold. We have not proved that PacketOwners forces
an affordable cut or an exchange meeting §3 in that graph.
This is a same-cap order construction. No smaller-cap inequality,
new numerical threshold or Lean theorem is claimed.

[Checks](packet_conversion.py) verify the accounting and the two
families, including direct output rank checks on small instances.
