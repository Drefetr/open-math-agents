# Reserving the supporting tips on a bounded family of selections

The three selections in [PivotForests](PivotForests.md) can reuse one tip many times. Here we pay for more selections and obtain a matching disjoint on **all** exterior vertices, including tips. For a linear neighbourhood with bounded incident triangle counts and few bare exits, $O(\log C)$ selections per round suffice for a linear matching, repeated $\Omega(C/\log C)$ times. The same proof allows larger triangle counts with an explicit price.

## 1. A deletion or a common assignment

Let $G$ have maximum order $n=L(C)$ at the least failing safe cap $C$. Write $M(k)$ for the largest triangle-free order with independence number at most $k$ and $B(d)=n-M(C-d)$ for $1\le d\le C$. Take a nonempty safe pool $P$ of size $p$, an exterior veto $Y$, and $H=G-(P\cup Y)$. Original safety excludes triangles and bare edges. In induced graphs recompute bareness.

In $H$ record the following objects without multiplicities.

* A vertex forming an original bare edge with a pivot or an original triangle with two pivots.
* An edge with a tip in $P$ and a tip in $H$.

Write $R$ for their total number, $E$ for the number of edge records. Keep all original pivot incidences. The list shrinks under deletion. Deleting one vertex per record leaves every intrinsic selection able to take back all of $P$ in $G$. This works because any selected exterior pair in a crossing triangle must still have a tip in the remainder. Consequently
$$
              S=R+p+|Y|-B(p)\ge0.                                  \tag{1}
$$
If this fails the indicated deletion already leaves more than $M(C-p)$ vertices at cap $C-p$.

Choose integer $\rho\ge1$. As long as some set $Z$ of current vertices contains all current tips of more than $\rho|Z|$ current edge records, delete $Z$. This is the tip move of [ReturnBudget](ReturnBudget.md), now including two-pivot singletons in the baseline. At termination the total deletion $D$ costs at most
$$
 a_\rho=
 \begin{cases}
 E & \rho=1,\\
 \min\{\lfloor E/\rho\rfloor,\lfloor S/(\rho-1)\rfloor\}
       & \rho>1 .
 \end{cases}                                                       \tag{2}
$$
Indeed every step destroys more than $\rho$ times its cost in distinct edge records, and the fall in (1) is at least the number destroyed minus the cost. If (1) ever fails, finish by deleting one vertex per remaining record. The test for $Z$ can use the [closure cut](TipCharges.md#4-a-common-certificate-without-enumerating-selections).

In $H-D$ assign one surviving tip to every remaining edge record, with at most $\rho$ edges per tip. Hall on $\rho$ copies of each vertex applies by the stopping rule. This assignment is fixed before taking any selections.

## 2. A matching with every exterior resource reserved

Let $0\le h<p$, $m=p-h$, $L=C-h$ and $q=5(\rho+1)$. Suppose
$$
                p+|Y|+a_\rho+(q-1)L < B(h+1).                     \tag{3}
$$
Choose $q$ disjoint intrinsic $L$-selections in $H-D$ by deleting earlier selections successively. The order bound (3) pays even for the last one. Each selection remains safe in $H-D$. A preassigned tip may have belonged to an earlier selection. Its use below is in the common graph $H-D$.

**Theorem.** For every assignment of each two-pivot triangle on these selections to one of its two pivots, there are $m$ contacts with distinct owners, using disjoint exterior resources. A singleton contact spends its selected point. A one-pivot triangle spends its selected pair **and the preassigned tip**. In particular no reserved tip is a selected endpoint of another chosen contact, even on a different selection. An uncharged pivot of a two-pivot triangle can recur. Ordering $P$ and assigning to the later pivot again gives the forest of PivotForests.

**Proof.** For $A\subseteq P$ let $Z$ meet every enlarged record owned in $A$. On each selection remove its points in $Z$ and one endpoint of every relevant selected pair whose assigned tip belongs to $Z$. This hits all ordinary records of $A$ there. Thus all of $A$ returns on that selection in the original graph and at least $|A|-h$ points were removed. Since the selections are disjoint, a point of $Z$ pays at most once as an endpoint and at most $\rho$ times as a tip. A pair is counted just once even when it has several owners. Hence
$$
               (\rho+1)|Z|\ge q(|A|-h).                            \tag{4}
$$
The extra one handles collisions between the two roles of a vertex.

Apply the [rank-three matching argument of SelectionLayers, Sections 2 and 5](SelectionLayers.md#5-paying-for-distinct-supporting-tips) to the **single combined list** of enlarged records. For clarity, on restriction to colours $A$ its matching complex has index at least $\lceil\tau_A/5\rceil$ in that paper's convention, where $\tau_A$ is the transversal number. The clash induction works since two intersecting records use at most five vertices, even if the intersection is between a tip and an endpoint. By (4) this index is at least $|A|-h$. Joining with $h$ dummy slots gives index at least $|A|$ on every nonempty restriction, so the colour argument gives all colours, at most $h$ on dummies. No independence between the lists on different selections is assumed.

More generally, one family of $q$ selections supplies $b$ such matchings disjoint even between matchings if $q\ge5b(\rho+1)$. Use $b$ copies of each colour and $bh$ dummy slots. For a restriction projecting to $A$, (4) gives index at least $b(|A|-h)$. The result serves at least $bm$ occurrences with at most $b$ per pivot. Trim to $bm$ and place successive occurrences, ordered by pivot, cyclically into $b$ batches. Each batch has $m$ distinct owners. Here the original ownership choice is shared across batches.

## 3. Reuse the order budget

A better price for many rounds permits the selections to change between rounds. Put $j=t-1$ and
$$
 a_\rho(j)=
 \begin{cases}
 E & \rho=1,\\
 \min\{\lfloor E/\rho\rfloor,\lfloor(S+2mj)/(\rho-1)\rfloor\}
        &\rho>1 .
 \end{cases}
$$
For any positive integer $t$ with
$$
          p+|Y|+a_\rho(t-1)+(q-1)L+3m(t-1)<B(h+1)                  \tag{5}
$$
one can make $t$ rounds, each using $q$ selections, with disjoint exterior resources throughout.

After each round restore all points except $P,Y$ and the actual reservations, then redo the preliminary deletion and the tip assignment. A reserved tip might leave an edge with other supports, so the original assignment cannot simply be reused. After $j$ completed rounds at most $3mj$ points are reserved. At least $mj$ distinct initial records have disappeared, since each served contact uses a different singleton or edge and loses its selected endpoints. Thus the surplus at restart is at most $S+2mj$, and the edge count never increases. Applying (2) anew proves (5). The family of selections in a round may depend on the ownership choices made in earlier rounds.

## 4. Actual diamonds around a centre

Take $P=N_G(x)$ of size $p\ge\eta C$ for fixed $\eta>0$. Include in $Y$ the centre, all exterior bare neighbours of $P$, and all exterior tips on edges of $G[P]$. Assume $|Y|=o(C^2/\log C)$. Then no singleton record remains. Suppose every edge from $P$ to $H$ has at most $D_0\ge1$ tips in $G$. The link at a pivot restricted to $H$ has maximum degree at most $D_0$ and order at most $C$, so
$$
                        E\le p C D_0/2.
$$
Fix $0<\epsilon<1$, put $h=\lfloor\epsilon p\rfloor$ and assume $D_0=o(C/\log^2 C)$. By the [Ramsey lower bound used in RankLoss](RankLoss.md#1-the-price-through-a-vertex), $B(h+1)>M(h+1)=\Omega_{\epsilon,\eta}(C^2/\log C)$. Choose $\rho=\lceil K D_0\log C\rceil$ with $K$ sufficiently large depending on $\epsilon,\eta$. Then $E/\rho$ uses less than a quarter of the budget, and $(q-1)L=o(C^2/\log C)$. Thus (5) with the uniform edge count permits $t=\Omega_{\epsilon,\eta}(C/\log C)$.

Each round now gives $p-h$ diamonds whose four vertices are disjoint within the round. The pivot and assigned tip are nonadjacent by four-clique exclusion. Each round uses only $O_{\epsilon,\eta}(D_0\log C)$ actual intrinsic selections. All exterior triples are disjoint **across all rounds**, and all but at most $2h$ pivots occur in at least half the rounds. This combines the resource guarantee of sequential greedy recovery with a sublinear number of selections per round. The earlier three-selection conclusion allowed a single tip to support every pair on a selection.

The tip bound concerns original contacts. If the same bound holds also on edges at $x$ and inside $P$, with $D_0=o(\sqrt{C/\log C})$, the internal edges contribute at most $pD_0^2/2$ exterior tips to $Y$ by [PivotForests](PivotForests.md#6-repeated-diamonds-at-a-large-neighbourhood). One must still check the bare exits.

## 5. Limits

The proof does not force (3) with bounded $\rho$, nor does a large disjoint packing itself give a reduction. It identifies a case in which shared tips can be removed from the obstruction at a quantified cost in selections. The first-failure comparison remains open. [Checks](reserved_boards.py) exercise the pruning, role collisions and the cover inequality.
