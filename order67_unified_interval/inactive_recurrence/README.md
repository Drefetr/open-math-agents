# Inactive lows at order 67

Assume G is $K_4$-free on 67 vertices with no safe fourteen-set, its marked graph has no good colouring and $33\le H\le43$. All counts are necessary conditions. **Every H still has survivors in this relaxation.** The aggregate defect is at most 30 throughout the interval under the embedded order-24 theorem and the deletion inputs below. With just the order-22 bound the coverage and contact inequalities and the rank recurrence remain valid.

## Main results

* [Rank.md](Rank.md) proves a new piecewise defect inequality in the reduced host. If $n_i$ counts highs of marked degree i, $P_B=5n_5+4n_6+n_7$ and m counts marked edges leaving the active set, then
  $$8P_B\le10m+\min(44\Delta-20r,28\Delta+12r,14\Delta+54r,10\Delta+70r).$$
  The proof retains extra terms for the actual crossing degrees and for departures from the best inactive distribution.
* [Coverage.md](Coverage.md) transfers private groups by the size of the comparison exterior. [Contacts.md](Contacts.md) bounds the price of internal and crossing incidences by charging active contacts separately at high and inactive middle vertices. Both apply before signing.
* [Boundary24.md](Boundary24.md) excludes 109 edges in the **full ambient graph** on any critical support of order 24. [Overlap.md](Overlap.md) excludes 108 there when $a=25,26,27$. At $H=33$ the stronger projected bounds below exclude **every** order-24 witness at $a=26,27$.
* [Projection.md](Projection.md) describes a second defect recurrence using the weighted deletion bound. The [weak table](baseline.csv) has 88 rows with order floor 22. The [fine table](profiles.csv) records 19,429 original and 19,325 reduced rows. The [summary](summary.csv) gives all 66 pairs $(H,r)$ in each mode. The short [interface](Interface.md) collects cuts for integration.

## Exact accounting

A bare edge lies in no triangle. All other edges are marked. A safe set contains neither a bare edge nor a triangle. All degrees $d=b+h$ are at most 13 because every neighbourhood is safe. Let R be the edge union of all minimal noncolourable marked subgraphs with isolates removed. Write A for its support, I for the remaining lows and B for highs ($b\ge6$). Critical minimum degree eight gives $A\cap B=\varnothing$. Put $a=|A|$, $r=67-H-a$ and

$$
k=\deg_R,\qquad E=\sum_A(k-8),\quad D=\sum_A(5-b),\quad
\Delta=\sum_I(6-b),\quad X=\sum_B(b-6),\quad s_C=\sum_C(13-d).
$$

Use $u=s_A$, $i=m_{AA}-|E(R)|$, $e=E+2i$, $Z=e+2b_{AA}$, $m=m_{AI}+m_{AB}$. Here $b_{CD},m_{CD}$ count unordered bare and marked edges once, and $l_{CD}=b_{CD}+m_{CD}$. Then $|E(R)|=4a+E/2$, $l_{AA}=4a+Z/2$. The number of marked edges outside R is $i+m+m_{II}+m_{IB}+m_{BB}$. Double counting gives

|Class|Bare incidences|Marked incidences|
|---|---|---|
|A|$2b_{AA}+b_{AI}+b_{AB}=5a-D$|$2i+m_{AI}+m_{AB}=D-E-u$ after R|
|I|$2b_{II}+b_{AI}+b_{IB}=6r-\Delta$|$2m_{II}+m_{AI}+m_{IB}=7r+\Delta-s_I$|
|B|$2b_{BB}+b_{AB}+b_{IB}=6H+X$|$2m_{BB}+m_{AB}+m_{IB}=7H-X-s_B$|

In particular $D=e+u+m$, $r\le\Delta\le6r$ and

$$
\begin{aligned}
K=l_{AB}+l_{AI}&=5a-Z-u,\\
l_{IB}&=13r-s_I-l_{AI}-2l_{II},\\
c=m_{AB}+m_{IB}&=m+7r+\Delta-s_I-2m_{AI}-2m_{II},\\
2l_{BB}&=13H-s_B-K-13r+s_I+2l_{AI}+2l_{II},\\
2b_{BB}&=6H+X-5a+D+2b_{AA}-6r+\Delta+2b_{AI}+2b_{II}.
\end{aligned}
$$

Also $2m_{BB}=7H-X-s_B-c$. Every left side is nonnegative and the doubled counts are even. Apply $l_{CC}\le\lfloor |C|^2/3\rfloor$ by Turán and $l_{CD}\le |C||D|$ for distinct classes. In particular
$\max(0,K-13r+s_I+2l_{II},K-6r+\Delta-m)\le l_{AB}\le K$.
Coverage supplies a further positive lower bound on $l_{AB}$.

At fixed a the budget change $r\mapsto r+1$, $H\mapsto H-1$, $\Delta\mapsto\Delta+\delta$ adds $6-\delta$ bare and $7+\delta$ marked slots to I before slack. It removes six and seven from the corresponding B baselines before X and slack. In the expression for $2l_{BB}$ the explicit size term falls by 26, with all other changes given by the displayed identity. Actual edges need not be preserved. The recurrence compares possible incidence lists, without assuming that removing a low gives a new obstruction.

## Triangle usage and crossing size

Let $T_{CCD}$ etc. count triangles of each unordered class type. If $\tau(f)$ counts triangles containing edge f, then for distinct C,D and remaining class L,

$$
\sum_{f\in CC}\tau(f)=3T_{CCC}+\sum_{D\ne C}T_{CCD},\qquad
\sum_{f\in CD}\tau(f)=2T_{CCD}+2T_{CDD}+T_{CDL}.
$$

Each sum is at least the respective marked count. The AA sum is at least $3T_R+i$, with $T_R=4a+E/2+\rho$, $\rho\ge0$ by column independence inside R. Indeed a kernel vector restricts nontrivially to some critical Q. Colouring its unsigned proper subgraph and using signs on the rest would colour Q. Each active link of R has at least k edges by minimum edge codegree two, and the sum of the link sizes in edges is $3T_R$. Triangles crossing A have exactly two crossing edges, so there are at least $\lceil m/2\rceil$ of them and $m\ne1$.

For the reduced mode use the [signing reduction](../integration/MiddleAudit.md). A partial signing with both signs in every touched triangle misses every critical witness by minimality. Delete its negative edges. Destroyed triangles retain a positive edge now bare. No safe set is created and all witnesses persist. Iterate to exhaustion, then add bare edges between nonadjacent pairs without a common neighbour until diameter is at most two. Now $66\le13d$ and the global triangle matrix has full column rank by the same signing test. Positive marked degree is at least five by the nonbipartite marked link. H may increase, and D and the inactive population may change. Use the corresponding row of the table for the **new** H if it is in the interval.

In the reduced graph join two marked crossing edges if they share a triangle. No component is bipartite since alternating signs there give a signing. The conflict graph contains no triangle, since three pairwise intersecting crossing edges form a star and three pairwise adjacent leaves would give a $K_4$. Thus $m=0$ or $m\ge5$. For five the conflict graph is a chordless five-cycle. Viewed as a cycle of ordered pairs, each step changes just one endpoint along an edge. If both coordinates change, the counts must be two and three. The three changes trace a triangle, and two are consecutive cyclically. Their fixed opposite endpoint is adjacent to all three triangle vertices, impossible. Hence the five crossings form a star with a chordless five-cycle on its leaves.

## Residual profiles and extremal consequences

The following maxima are over the original-host relaxation. The last two columns refer **only to a=24**. The other columns allow all active orders. The defect maximum and debt-plus-defect maximum need not be attained on the same row.

|H|r range|e cap|Δ cap|D+Δ cap|Δ cap at 24|minimum bare sum on I at 24|
|---:|---:|---:|---:|---:|---:|---:|
|43|0|24|0|62|0|0|
|42|0–1|30|6|66|6|0|
|41|0–2|34|12|67|12|0|
|40|0–3|40|18|69|18|0|
|39|0–4|46|24|67|24|0|
|38|0–5|50|30|67|30|0|
|37|0–6|56|30|65|27|9|
|36|0–7|56|29|63|25|17|
|35|0–8|52|28|61|24|24|
|34|0–9|52|26|59|21|33|
|33|0–10|46|24|50|19|41|

For $33\le H\le37$ at $a=24$, these bounds force $\sum_I b\ge8r-40$ by taking the minimum of the five margins. At 33 highs, at most one of the ten inactive lows can have bare degree zero, since each such low uses five units beyond the compulsory defect one. At least 51 edges go directly from A to B, and $90\le K\le100$. Thus $l_{BB}\le189$ even without charging IB or slack.

At $H=33,a=24,\Delta=19$ the only surviving $(e,D)$ are $(20,24),(20,25)$. Hence $E=e=20$, $i=0$, and R equals a 106-edge minimal core. In the reduced table $m=0$ or 5. At five, $D=25$ and $u=0$. If the star centre lies in A it has $k=8,b=0$, since it has five other marked neighbours. The adaptive bound gives $8P_B\le10m+636$, so $P_B\le79$ at zero and $P_B\le85$ at five. An inactive defect at least three costs at least 16 further units. The next restriction is to enforce this star or empty cut together with actual high contacts and the degree-eight links, which are projected separately here.

For $H=33$ and $a=26,27$ the e caps are 30 and 32. Any order-24 core requires $E\ge20+14$ or $20+18$ respectively by the R version of [Overlap.md](Overlap.md). This excludes the two combinations independently of simultaneous selection. At $a=25$ such a witness forces $28\le E\le30$.

For general $a=24$, the [critical frontier](../critical_transfer/Frontier.md) gives $(M_Q,f_Q)=(106,1\ldots7),(107,1\ldots10),(108,4\ldots9)$ for edges and degree-ten vertices. Its degree-nine count is $2(M_Q-96-f_Q)$. Each ten has at least three neighbours of degree at least nine. Put $w=|E(R)|-M_Q$. The ambient cap gives $w\le2$, $f_Q\le f_R\le f_Q+2w$, $n_9(R)=E-2f_R$, $n_8(R)=24-E+f_R$. Also $\rho\ge1+[w>0]$ by Boundary24. At $H=43,e=24$ no internal bare edge is possible and the coverage rows imply $u\le4$ and $94u+32m\le882$. At $m=0$ every high in the reduced graph is pure by the rank bound.

## Dependencies and replay

The working reference is research/order67-ten-high at `f1650b9b13b78865dddfbf8db2b5320e19f3e30f`. The order-22 baseline uses the critical degree and excess results of order67_exclude46 and order67_exchange45, the original strong contact theorem and the private-group inputs identified in Coverage.md. The order-24 branch adds the embedded transfer at `4a46208`, the order-43 audit and strict result through `f91105b`, the 106-edge theorem at `f1650b9` and the lower-frontier model at `c85eba5`. The rank and active-contact developments use the reductions described at `007051b` and `510e6e5`. Historical continuation calculations that are absent from a shorter checkout remain imported hypotheses. There is no claim here of replaying all historical enumerations.

Run `bash replay.sh` from this directory with Python 3.10 or newer, NumPy and g++ with C++17. The script checks both link enumerations, coverage certificates, boundary gaps, local inequalities, priced projection and all three profile tables. With Lean on PATH it also checks [Inactive.lean](Inactive.lean), tested with Lean 4.33.1. Lean covers the arithmetic implications and list charge bound. The graph arguments and finite computations remain separate.
