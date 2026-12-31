# Paying for a common matching by returning the whole pool

**Result.** A shortage in one supported matching has a price at every depth. These prices add over the Ramsey jumps of a **single** independent pool. The baseline is the cost of making the whole pool returnable. In a range above this baseline one preliminary deletion gives a full matching in every surviving selection of the required size. Otherwise the same procedure can give an affordable smaller-cap reduction. There is no proof that every first failure has a pool in that range.

The deletion argument uses both endpoint collisions and shared tips. The full-matching regime and the basic bound have elementary proofs. Only the optional three-group improvement uses [Selection layers](SelectionLayers.md).

## 1. Accounting in the physical remainder

In [one minimum-marked first failure](StructuralGuide.md) let $P$ be independent of size $p\ge1$, let $Y$ be an initial deletion outside $P$, and put
$$
 H=G-(P\cup Y),\qquad B_d=\Delta_d(C)-p-|Y|,\qquad Q=B_p+1 .
$$
Assume $B_p\ge0$. For $1\le d\le p$ write $L_d=C-d+1$, $m_d=p-d+1$. After $j\le B_d$ further deletions from $H$ the smaller-cap theorem gives an intrinsic $L_d$-selection. This selection stays safe in $H$ with the deleted vertices restored.

In any induced remainder $W$ of $H$ keep the following records, counting each **once** regardless of how many labels use it.

* A point $x$ in $W$ with an original bare neighbour in $P$.
* An edge $xy$ in $W$ with a tip in $P$ in the original graph and a tip in $W$.

Keep the full list of labels at every record. Write $R(W)$ for the record count and $R=R(H)$. A supported matching uses distinct labels and pairwise disjoint records. For every pair it also uses a distinct tip in $W$ outside all selected points. If the records are inside an intrinsic selection, any tip in $W$ already lies outside that selection.

Deletions never create records. In particular a newly bare pair in $W$ cannot block a return, since no intrinsic selection uses it. If all records are gone, every intrinsic selection takes all of $P$ in the original graph. Conversely any surviving record gives such a selection blocking a return, using the singleton or the supported pair itself. Thus the minimum further deletion cost $c$ for a universal return is exactly the hitting number of the singletons and all triples consisting of a pair record with one of its current tips.

For every deletion $D$ of $j$ points of $H$,
$$
                  Q\le c\le j+R(H-D).                            \tag{1}
$$
Indeed $c\le B_p$ would reduce to cap $C-p$ at order above $M(C-p)$. For the upper bound delete one endpoint of every surviving record. Consequently **every** sequence of moves losing $w_i$ records for $z_i$ deletions satisfies
$$
             \sum_i(w_i-z_i)\le R-c\le R-Q.                      \tag{2}
$$
If the rightmost bound is crossed, finishing by endpoints exhibits the smaller-cap reduction. This is why the last step may pass the depth budget.

## 2. Two moves and a common certificate

Fix rational $\rho\ge1$. Repeat either available move in the current graph $W$.

1. Delete an endpoint belonging to more than $\rho$ records.
2. Delete a nonempty tip set $Z$ such that more than $\rho |Z|$ pair records have their entire current tip lists in $Z$.

The second move uses [the closure cut](TipCharges.md#4-a-common-certificate-without-enumerating-selections), recomputed on the current graph. A tip may itself be an endpoint. Additional losses from that fact only help. Every step has $w_i>\rho z_i$. There are at most $|H|$ steps and the cut and the endpoint counts take polynomial time for a given pool.

At termination all endpoints have record degree at most $\lfloor\rho\rfloor$. Every set of $a$ pair records has at least $a/\rho$ available tips by applying the stopping condition to their union. Thus among any $g$ records of a matching in an intrinsic selection, at least $\lceil g/\rho\rceil$ can receive distinct tips, counting bare contacts as free. To see this give each singleton its own dummy and use a minimum bipartite cover. If the cover uses $u$ records and $v$ tips or dummies then $g-u\le\rho v$. At $\rho=1$ even the entire pair list has a single injective tip assignment.

**A forest on any given selection.** Let $T$ be intrinsically safe in $W$, and let $A\subseteq P$. Put $m=|A|+|T|-C>0$. For any subset $J$ of $A$, a cover of its records in $T$ has size at least $|J|+|T|-C$, since removing it permits the return of $J$. Order $T$ arbitrarily and project each record to its last point. The projected neighbours of $J$ form such a cover. Hall with deficiency therefore matches $m$ distinct labels to distinct last points. Lift each chosen incidence to one actual record.

These $m$ records form a forest after padding each singleton with a private leaf. A cycle would give its latest point two incoming edges. The forest has maximum degree at most $\lfloor\rho\rfloor$ and splits into that many matchings by colouring back from a leaf deletion. The labels are already distinct. If desired one may instead use three matchings by [the one-selection theorem](SelectionLayers.md#3-one-selection) applied to $A,T$ in $G$. Its selected record pairs have surviving tips since $T$ is intrinsically safe in $W$.

Hence on this **same** selection a single supported matching has size at least
$$
               \left\lceil\frac{\lceil m/g\rceil}{\rho}\right\rceil,
    \qquad g=\min\{3,\lfloor\rho\rfloor\}.                       \tag{3}
$$
The elementary version takes $g=\lfloor\rho\rfloor$. The preliminary deletion works simultaneously for every $T$ and $A$. The assignments may depend on them.

## 3. Using the full-return baseline at a smaller depth

Fix $d$ with $B_d\ge0$. Put $S=R-Q$. If $S<0$, (1) already gives descent. Otherwise take
$$
                        \rho=1+\frac{S}{B_d+1}.
$$
The procedure must stop within $B_d$ deletions. Reaching $B_d+1$ or more would violate (2) by strictness. Thus one can apply (3) with $m=m_d$ on every intrinsic $L_d$-selection of this remainder, and at least one exists. The matching and tips also work in $H$.

In particular for $m_d\ge2$ we get a **full single matching of size $m_d$** whenever
$$
                      (m_d-1)(R-Q)<B_d+1 .                       \tag{4}
$$
Then $\rho<2$ and $m_d/\rho>m_d-1$. For $m_d=1$ one contact always works. The previous [ordered edge count](TipCharges.md) started the single-matching test at $\lceil m_d/3\rceil$. Here the gain comes from spending surplus to remove endpoint collisions before selecting any labels. When $R=Q$ no move is possible even at $\rho=1$ in $H$ itself.

## 4. All depths charged along one sequence

For eligible $d$ let $K_d$ be the largest size of a supported matching inside **one** intrinsic $L_d$-selection of $H$, capped at $m_d$. It is positive. Define
$$
 \lambda_d=\min_{i=1,2,3}
       \max\left\{i,\frac{\lceil m_d/i\rceil}{K_d}\right\}.
$$
Equivalently it is the first $\rho\ge1$ at which the bound in (3) can be at most $K_d$. The elementary variant minimizes over all positive integers up to $m_d$ instead. Both give $\lambda_d=1$ exactly at full delivery.

For $0\le j<Q$ put
$$
           r_j=\max_{d:\ B_d\ge j} \lambda_d .
$$
The set is nonempty since $B_p=Q-1$. Then
$$
                   \boxed{R\ \ge\ c+\sum_{j=0}^{Q-1}(r_j-1)
                           \ \ge\ \sum_{j=0}^{Q-1}r_j .}          \tag{5}
$$

**Proof.** At a remainder reached with $j<Q$ deletions, take the largest available ratio $u$ among endpoint degrees and numbers of pairs supported entirely by $Z$ divided by $|Z|$. There is a record by (1), so $u\ge1$. This very remainder is terminal at rate $u$. It has an intrinsic $L_d$-selection for every eligible $d$ with $B_d\ge j$. Its supported matching is also available in $H$ because restoring vertices preserves intrinsic safety and all reserved tips. Apply (3) separately to obtain $u\ge r_j$. No equality between the selections is used.

If $r_j>1$, execute a maximizing move, deleting $z$ points. Its surplus is at least $z(r_j-1)$, paying the next $z$ terms in (5), truncated at $Q$, since $r_j$ is nonincreasing. Stop at $j\ge Q$ or $r_j=1$. Apply (2). In particular this adds costs only on disjoint intervals of the same deletion path. It never sums independently optimized bills. Upper bounds on $K_d$ may be substituted, capped at $m_d$, to get a sufficient descent test.

The sum can be evaluated in blocks. With $B_0=-p-|Y|$, depth $d$ contributes
$$
 \big((B_d+1)_+-(B_{d-1}+1)_+\big)
       \max_{e\ge d}\lambda_e
$$
to the final sum in (5), ignoring empty intervals. There is no assumption on successive Ramsey jumps.

## 5. Local controls

For independent labels $i$ take disjoint private pairs $x_i y_i$ joined at both ends to $i$. Give each pair a nonempty set of further tips, drawn from a common independent set $U$. Each $u\in U$ has a private leaf. Add no other edges. The rank is $2p+|U|$ by the disjoint labelled triangles and the leaf edges. In $H=G-P$ all endpoints and leaves form an intrinsic maximum. Its supported matching number is exactly the matching number of the pair-to-tip incidence graph. The universal deletion cost equals that same number by bipartite cover duality, paying either an endpoint of a pair or a tip.

If all $p$ pairs use the same $k$ tips, $1\le k\le p$, the largest possible supported count on this maximum is $k$, and the tip move on all tips has ratio $p/k$. This attains the local packing estimate for $p/2<k\le p$. The examples are below Ramsey order. They do not assert equality in (5) at a first failure.

The entire argument also works in any four-clique-free graph of rank $C$ with local budgets
$$
 B_d=\min\{|D|:s(H-D)<L_d\}-1 .
$$
These are nondecreasing and (1) holds since a universal return leaves rank at most $C-p$. Use $B_0=-1$ here. In the shared-tip example the local $B_d$ equal $\min(k,d)-1$. Deleting fewer leaves a tip and loses fewer than $d$ points of the displayed selection. Deleting all tips costs $k$ and loses $p$ points. For $d\le k$, deleting $d$ leaves also suffices. A selection using a tip can then take at most $p$ endpoints and at most $k$ points from the tip-leaf pairs, while a selection omitting all tips loses the $d$ leaves. Also $K_d=\min(k,m_d)$ by retaining both ends of the required pairs and trimming elsewhere. In particular $p=4,k=2$ gives the two positive-rate intervals $r_0=2$ and $r_1=3/2$.

[Checks](return_budget.py) compare direct deletions and matchings with the bounds and verify the common procedure and cumulative accounting on small inputs. The outstanding question is whether the simultaneous surplus and actual contact counts can always force a reduction or a useful full delivery. The latter alone would still require a decoder.
