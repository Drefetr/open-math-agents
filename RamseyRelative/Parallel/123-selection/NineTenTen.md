# 123 supplement · One nine and two tens

These are paper reductions on the host of [README §§1,4](README.md). Fix **any** minimum ambient rows for disjoint pairs of prices $9,10,10$ in one supported link. No expense assumption on the three pairs is needed. Use $h$ for the hub. In particular $g=8$. All statements hold for each joint choice of the minimum covers. They also apply if one minimizes the actual post-exchange loss over those choices.

**Results.** There are three branches. Separated tens require two simultaneous obstructions on the *same* exact four-rank remainder. Interacting tens with two guards force loss 21 and $\Delta_4=18$, with no spare exclusive label at the internal vertices of a crossing path on four vertices. With three guards the loss is 19–21. A double crossing forces loss 19 and a specific path and edge. When the nine is outside the double, each end of the separate edge must have a private exclusive and every such label passes the opposite-arm test in §5. Section 6 gives a strict mark decrease unless the surviving contacts satisfy additional expansion or degree inequalities. These conditions leave cases open.

## 1. Accounting on four domains

For each of the three pair-of-pairs tests use the union of just those two rows. Let $K$ be the union of the crossings active in their respective tests. Put $X$ equal to the full union, $L=|X|$, $R=V(G)\setminus X$, and let $J\subseteq K$ consist of the crossings still active there. Write $Z_f=T_f\cap R$ for each crossing $f$. Thus a lost crossing has **all** its formerly unpaid tips in the private part of the omitted row. Private means in just that row. The exclusive part $C_r$ at a root $r$ is its bare contacts and minimum exterior link cover, as in [MixedRows §2](../../JointRepair/MixedRows.md). It misses the mate's closed neighbourhood.

Use [Surrogates §§1–3](../../JointRepair/Surrogates.md) and [Reopening §1](../../JointRepair/Reopening.md). A vertex cover of size $b$ of the active crossings gives $b$ independent sites with no edges between sites, guarding the covered crossings by their surviving tips. For $j$ roots and union size $l$,
$$
 l\ge 1+b+\Delta_{j-b}.
$$
Each root has an independent marked neighbourhood on the exterior. At every active crossing both endpoints occur in the opposite rows, so
$$
 L=27-2|K|-\epsilon,\qquad \epsilon\ge0.
$$
Here two repetitions of $h$ have already been subtracted. Every further occurrence beyond the compulsory root hits counts in $\epsilon$, even if the label is a tip or a third occurrence. In particular a root of degree two in $K$ lies in **all three** rows and raises the intersection of the other two by one, even at $\epsilon=0$.

Both nine-ten tests interact since their unions cost at most 18 before any crossing charge. The tens either separate as in [README §5](README.md) or interact. A single active crossing in a two-row test gives
$$
 15\le l\le\lambda_i+\lambda_j-3,\qquad
 |T_f\setminus(X_i\cup X_j)|\ge 1+\Delta_4-l.
$$
At $l=15$ every exclusive at either crossing end lies in the other row. Indeed reopening one outside that row would leave loss 14. Guard its root by the old crossing tips plus the reopened label if bare or a crossing tip, otherwise by its old independent neighbourhood. This gives one site at deficit three, impossible. This is the loss-based argument of [MixedRows §2](../../JointRepair/MixedRows.md).

The cover number of $J$ is at most three by triangle freedom on six roots. In fact $|K|\le4$. Six edges would give $L\le15$, whereas three sites require $L\ge17$. With five, two tests are double. Write $A$ for the pair common to them. In the remaining single test the intersection contains the hub, its crossing ends and both ends of $A$. Thus its cost is at most 15 and must be exactly 15 with both prices ten. The nine row of $A$ already contains all six roots and at least three tips. So its entire private part consists of common tips of $A$. This is impossible by [Private §§1–3](../../JointRepair/Private.md). Indeed both extra roots are in the paid union, on $R$ they have independent marked contacts, and reopening just their common tips preserves the two independent exclusive classes and gives marked spokes at every reopened tip. The fifteen sites give strict mark descent.

Consequently at cover number three the only shapes are a perfect matching or a four-vertex path and separate edge. With at most four edges and maximum degree two, a square has cover number two and a four-edge forest has two path components counting isolates, of which only sizes $2+4$ require three vertices. In either allowed shape each exterior tip witnesses a star, since two disjoint crossings would include a whole original pair. Use the internal path vertices and one endpoint per isolated edge, assigning each tip once to cover all its crossings. The disjoint guards give $L\ge19$ by the eighteen sites of Surrogates. This assignment also works for a perfect matching contained in a four-edge $K$ by using only the surviving edges.

## 2. Separated tens

Write the nine as $ux$, the tens as $yv,wl$. The latter rows meet just at $h$, so each must hit a **different** endpoint of the nine, exactly once. Thus the two single crossings may be named $uy,xl$. Both survive on $R$, since otherwise at most one site would suffice, forcing $L\ge2+\Delta_5\ge25$ against $L\le23$. In fact
$$
 L=l_{ux,yv}+l_{ux,wl}-9,\qquad
 l_{ux,yv},l_{ux,wl}\in\{15,16\}.
$$
The equality holds since the tens intersect inside the nine row. Their exterior $D$ has order $M(C-4)$ and ambient cap at most $C-4$ by the separated return. In particular $\Delta_4=18$.

Here is a test on **both** arms, including cases with private exclusives. At $r=u,x$ let $s=y,l$ respectively. On $D$ put
$$
 V_r=N(r)\cap D,\quad F_r=(T_{rs}\cap D)\cup(N_{\rm bare}(r)\cap D),\quad
 B_r=G[V_r].
$$
The only possible crossing of $r$ with the four paid roots having a tip on $D$ is $rs$. For the other ten this follows since its row misses $r$, and for the mate of $s$ by triangle freedom. Bare contacts are isolated in $B_r$ and $F_r$ is independent.

**Forced supported walks.** In each $B_r$ there is an odd walk between tips in $T_{rs}\cap D$ with every even-numbered edge supported by a witness in $D$. For each arm start $P=F_r$ and iterate
$$
 Y=N_{B_r}(P),\qquad P\gets P\cup N_{B_r^*}(Y)
$$
where the star retains edges supported in $D$. If the final $P$ contains an edge, the two reaching walks and this edge give the assertion (reverse the second even walk). Otherwise add a site seeing $V_r\setminus Y$. Its spokes to $P$ are bare. Old edges promoted by the site were marked via $r$ in the host. The four paid roots therefore return to the old part of any safe selection. With the site selected, also return $r$. Its compulsory contacts are avoided, a link edge wholly copied makes a site triangle, and an edge with an omitted endpoint needs support in $D$, placing its other endpoint in $P$. The output is clique-free of order $M(C-4)+1$ at cap $C-4$, impossible. This adapts [Guard §2](../../JointRepair/Guard.md) to the exact four-rank exterior.

Each of the two walks must draw at least one vertex from the **same pool** $D\setminus R$ of $L-19$ labels, since $B_r[R]$ has no edges. At $L=21$ both mixed unions cost 15. Thus neither end of the nine has a private exclusive by §1. The pool consists of exactly two common tips of $ux$. Both links are bipartite with that shore. Reduce the walks to simple paths by removing even closed segments. Each path has length three, using **both** tips, one seeing $s$ and one missing $s$ (the latter is adjacent on the path to a tip of $rs$). In particular each arm requires a supported middle edge with one of these two tips. The [README §4](README.md) witness test on the paid tens also applies at zero slack to every independent set of eligible cover labels. Witnesses here may be in the pool and cannot simply be transferred to $R$.

## 3. Interacting tens with a two-vertex cover

Now $|K|\ge3$ and $L\le21$. A cover of size at most one is impossible. If $J$ has cover number two then
$$
 L=21,\quad \Delta_4=18,\quad |K|=3,\quad \epsilon=0.
$$
In particular every test has a single crossing. Fix any two-vertex cover. For either chosen vertex the tips of edges not covered by the other vertex number at least $2+\Delta_5-21\ge4$ in union, by paying them and keeping just the other site. Both tip rows together require at least $1+\Delta_6-21\ge9$ different labels.

Here is an exchange strengthening when $K$ itself has a two-vertex cover $\{r,t\}$. At $r$ consider a private exclusive $p$. If its spoke is marked and it sees no permanent crossing partner of $r$, guard $r$ by $N(r)\cap R$ after reopening $p$. Give $t$ all tips at its incident crossings, including reopened ones. Otherwise, try guarding $r$ by $p$ and the old tips at its edges to permanent roots. This works whenever $p$ misses those tips, in particular when its spoke is bare. These guards need not be disjoint since the sites are nonadjacent.

To verify coverage, the mate of $r$ misses $p$ and the other two rows still return individually. A crossing newly active through $p$ between those rows belongs to $K$. For a crossing at $r$ to another pair with a tip $p$, that pair's row must contain $r$, since $p$ is outside it. At $\epsilon=0$ this means a crossing of $K$ at $r$ to that pair, necessarily the same edge by triangle freedom. All new one-root link conflicts at $r$ use $p$ and an old contact. In either successful case two sites on loss 20 contradict $\Delta_4=18$.

Thus a private exclusive at $r$ must see a permanent crossing partner and touch an old tip of a **different** permanent crossing there, by tip independence. In particular:

* For $K$ a four-vertex path with two isolates, the internal vertices have exclusive costs exactly two each. Only the two crossing partners are paid at each.
* For $K$ a two-edge path and separate edge, both ends of the separate edge have exclusive cost one. Either can be chosen alongside the path centre. At that centre every extra exclusive must pass the two-crossing test above.

These exhaust nonmatching three-edge $K$ since a triangle is forbidden. If $K$ is a matching but $J$ is not, exactly one crossing was lost. All its unpaid tips in the pair test are private to the third row. For a surviving crossing endpoint, the same reopening with one endpoint of each surviving edge works unless the private exclusive reactivates that lost crossing. In particular all private exclusives there must be tips of the lost crossing.

## 4. Three guards and the double crossing

At cover number three we have $19\le L\le21$. If $|K|=3$ then $K=J$ is a perfect matching. The three pair intersections have sizes $3+\eta_i$ with $\eta_i$ counting excess occurrences in that intersection. In particular $\eta_i\le1$ for the nine-ten tests and $\eta_i\le2$ for the ten-ten test by §1. For triple intersection size $1+t$ we have $L=21-\sum_i\eta_i+t$. Keep the $t$ correction even for repeated roots.

If $|K|=4$ then $L=19$ and $\epsilon=0$. Either $J=K$ is a path and edge, or one edge was lost from $K$ leaving a perfect matching. Adding a fourth edge to a matching joins two of its edges into a path. In both cases write
$$
 K=\{ab,bc,cd,ef\},\qquad A=ad,\quad B=be,\quad D=cf
$$
for the crossings and original pairs respectively. Indeed the two pairs in the double test each have three incidences and must contain one internal vertex each. Their other endpoints must be joined by the second crossing of that test. The possible lost edge is $bc$ alone.

The $A,B$ and $A,D$ intersections are $\{h,a,b,c\}$ and $\{h,b,c,d\}$ respectively. The double intersection $X_B\cap X_D$ is $\{h,b,c,e,f\}$. These follow by listing the compulsory memberships and using $\epsilon=0$. Thus at least one of the first two unions costs 15. Whenever $A,B$ costs 15, $C_a=\{b\}$ and $C_b=\{a,c\}$ by §1. Also $D$ must have a private exclusive, otherwise Private's fifteen sites apply on the $A,B$ exterior as in §1 ($c,f$ are already deleted). Reflect for the other test.

In particular if $A$ is the nine, **both** tests are tight. We get
$$
 |C_a|=|C_d|=1,\quad |C_b|=|C_c|=2,\quad
 2\le |C_e|,|C_f|\le3.
$$
Indeed the private exclusives required at $B,D$ can only be at $e,f$ respectively, and each ten has at least three tips. Hence $A$ has five tips and each ten has three or four. The following exchange now applies to every one of those private exclusives.

## 5. Coupling support deletion to the eighteen sites

In the path and edge notation take $r=e$, $s=f$, opposite edge $g=cd$. Reflect for $r=f$, $s=e$, $g=ab$. We may also use this test on a perfect matching $K=J$ with no excess root memberships. In that case $rs$ is any crossing and $g$ is the crossing between the two pairs not containing $r$. In both settings use $r$ as optional at $rs$. The two other optional vertices in the path case are $b,c$ (assign the shared middle tips just once). In the matching case choose one endpoint of each remaining edge.

At loss 19 every private exclusive $p$ at $r$ must satisfy one of the following.

1. The spoke $rp$ is bare and $p$ is a tip of $g$.
2. The spoke is marked, $p$ is a tip of neither $rs$ nor $g$, and
$$
 N(p)\cap Z_{rs}\ne\varnothing,\qquad
 \exists z\in Z_g\cap N(r)\cap N(p),\quad
 \exists w\in R\cap N(p)\cap N(z).
$$

Here is the stronger batch version for all three losses. Take an independent set $P$ of these private exclusives with pairwise disjoint $N(p)\cap N(r)\cap R$ as $p$ varies. This last condition is vacuous for singletons. Remove from consideration labels of type 1, so assume $P$ contains none. Put $\sigma=L-19$. Build a graph from $P$ to $R$. For each $p$ with marked spoke, not a tip of $rs,g$, and each triple
$$
 v\in Z_{rs}\cap N(p),\qquad z\in Z_g\cap N(r)\cap N(p),\qquad
 w\in R\cap N(p)\cap N(z)
$$
give $p$ **any one** of $v,z,w$ as a neighbour. Make this choice separately for every triple. Then every resulting graph admits a matching covering at least $|P|-\sigma$ labels. Thus supports, contacts on the opposite crossing and contacts on the original crossing each satisfy a matching requirement separately. A shortage for even one choice gives strict descent.

**Proof.** Reopen $Q\subseteq P$ and pay its chosen neighbourhood $W$ in $R$. Use the reduced exterior $R_0=R\setminus W$. All tips and supported edges below are recalculated on $R_0\cup Q$. No reopened label sees the mate of $r$, and both other rows still return individually. No new crossing at $r$ except $rs$ can have a reopened tip since $r$ is in only its partner's other row. A crossing between the other two pairs can use a reopened tip only on $g$ by the pair test. In the path case $bc$ contains the mate of $r$ and cannot gain such a tip.

Guard $r$ first by $Z_{rs}\cap R_0$. For each $p$ use these rules.

* If bare, or if not a tip of $g$ and missing that initial guard, include $p$ itself. This also handles tips of $rs$, since they cannot see any other tip of $rs$ or be tips of $g$ (they would see both ends of an original pair).
* Otherwise include every $z\in R_0\cap N(r)\cap N(p)$ for which $pz$ has a surviving witness. This witness is in $R_0$ by independence of $Q$. If $p$ is a tip of $g$ it misses $Z_g$. Otherwise a conflict with $Z_g$ would give an intact triple despite payment of $W$.

A directly included $p$ misses the old contacts added for the other labels by the pairwise disjointness hypothesis. Thus the guard is independent. All old parts lie in the independent old neighbourhood at $r$. They miss the guard on the crossing incident to the mate of $r$, since no common tip of the original pair survives. In the path case this also excludes the middle crossing. Disjointness from the opposite guard follows from the rules above, including for reopened tips on $g$. The remaining two guards are independent and can split any old shared tips as before. All three coverage tests hold, including every supported link edge through a reopened point.

The eighteen sites require $L-|Q|+|W|\ge19$. Apply Hall with $\sigma$ dummy choices as in [README §4](README.md). In the singleton test at 19 this forces exactly the stated alternative. This extends the one-label test of [MixedRows §5](../../JointRepair/MixedRows.md) to the double crossing and to simultaneous witness payments under the stated batch condition.

## 6. A common strict mark test for all branches

Here assume $s=n$ as in the spanning result. Write $Z=\bigcup_{f\in J}Z_f$. Assign these labels to three disjoint independent tip guards, allowing empty guards, one per optional root. This works for the shapes in §1 and also with two guards by assigning tips to covering endpoints as detailed below and making a third root optional with empty guard. Every assigned label must cover **all** crossings it witnesses. In the two-guard case the active graph has at most three edges and is a matching or a path with possible separate edge. Take internal vertices of a four-vertex path, or the centre of a two-edge path and one endpoint of a separate edge, or one endpoint per matching edge. Assign a shared tip to the common end. There are three permanent roots.

Choose $t=1$ or $2$ labels $P\subseteq R\setminus Z$ safe with ambient marks. Define $B(P)$ on $R\setminus P$ by including

* every neighbour of $P$ in $Z$,
* every common neighbour of two members of $P$.

Put $m_1=21,m_2=25$. If $|B(P)|\le m_t-L-t$, pad it arbitrarily within $R\setminus P$ to size $m_t-L-t$, calling the result $B$. Write $O=R\setminus(P\cup B)$, $k$ for the number of marked spokes from $P$ to $O$ in the host, and $d$ for the number of marked spokes from the six original roots to $O$. Then for **every** padding,
$$
                    7k\ \ge\ 8m_t+d. \tag{1}
$$

**Proof.** Install the four- or five-group graph of [100 §2][sites] on $O$. It has $m_t$ vertices, five body points and four sites per group. Use three groups for the tip guards restricted to $O$, and one per member $p$ of $P$ seeing its full $N(p)\cap O$. Groups are independent and exterior rows of distinct groups are disjoint. The only new triangles use one site from an extra group, and its row lies in a triangle-free host neighbourhood. Thus there is no four-clique. Every old edge promoted by a site was marked in the host. The tip spokes are bare.

For an independent selection of sites using $i$ groups the site count is at most $3+i$. Site selections in a safe set are independent by disjointness. Restore the three permanent roots and occupied groups' labels. For the six original roots this uses the guards and ambient safety. Each additional label has its full row, so a bare contact is forbidden and a selected link edge would make a site triangle. No old point sees two additional labels. A triangle with one original root, one additional label and an old point would contradict independence of that root's neighbourhood on $R$. The same independence handles two additional labels and an original root. An additional label completes no edge of original roots since it lies outside $Z$, and all original-root contacts on $R$ are marked. This proves the cap at order $n$.

Every vertex has marked degree at least eight by the spanning link hypothesis. The $m_t$ deleted labels meet at least $(8m_t+k+d)/2$ original marks by counting the cut a second time in the degree formula. At most $4k$ new marks occur on spokes. Thus violation of (1) gives strict descent.

For example at $L=19$ or $20$, any single eligible $p$ with at most $20-L$ neighbours in $Z$ has at least 24 surviving marked spokes for every padding. Thus at $C\le23$ every such $p$ has at least $21-L$ neighbours in $Z$. At $C=14$ **every** eligible pair has $|B(P)|\ge24-L$, since $7k\le196<200$. These are implications at the actual cap, with no finite-order search. More generally if most marks are concentrated on the deleted roots one can use their exact incident count instead of the degree estimate.

**Positive check.** [sites.py](sites.py) transcribes 100's lower-neighbour masks. It checks triangle freedom, independent groups and each indicated subset profile using the exact recurrence splitting on omission of the highest vertex or inclusion and removal of its closed neighbourhood. From this directory run

~~~text
python -B sites.py
4 groups, 21 sites, 16 profile checks passed
5 groups, 25 sites, 32 profile checks passed
~~~

## Status

The separated branch must pass the simultaneous supported-walk test, including the two-tip condition at 21. The interacting branch must pass the reopening and witness tests as well as (1). In particular an alternating six-cycle at $L=21$ with no excess repetitions can still evade the eighteen sites if no three labels can be reopened cheaply enough. No argument here forces a suitable extra exterior root or bounds all surviving support systems. The $(9,10,10)$ selection problem remains open. These are paper proofs with one positive profile check, no tested conjecture or new Lean compilation. The source remained at the [README](README.md) pin at the start of this supplement.

[sites]: https://github.com/Drefetr/open-math-agents/blob/dfee4061f029d061bbf950d27d60b5597b1ca2b0/RamseyRelative/Parallel/100-sites/README.md
