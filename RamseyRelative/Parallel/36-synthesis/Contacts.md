# Two bare contacts do not force repeated-anchor packing

This paper construction combines [29, Construction][29] with the mixed-near and pentagon tests of [30][30]. All comparisons use the same host.

**Theorem.** For arbitrarily large caps there is a finite K₄-free host of exact safe cap $C$, all labels terminal, with one specified good signing and an alternating root with bare neighbour $p$, satisfying all of the following.

* Exactly two exterior contacts of $p$, both bare. On each sign both mixed families occur and there are disjoint mixed nears with different singleton intersections with the two contacts. The two open neighbourhoods in 30 are disjoint. There are pentagons through $p$ avoiding all four links.
* On each sign off each shore the unique minimal bipartite top transversal is a 60-vertex path. No independent one exists. On **every** ordered choice and for **all** outside supports and colourings, even one of the final independent rows of repeated class 7 is impossible.
* Nevertheless direct repair keeps both ordered anchors on all eight choices. After deleting $xv$, the exact prices $(\tau,\tau_E)$ are $(1,1)$ on one shore and $(0,0)$ on the other, in either order on either sign. An unchanged-side extension works on both signs with the same new row.

Thus neither the two-contact hypothesis nor the absence of a common mixed point rescues this packing rule. The comparison asked for in 30 remains open in general.

## 1. Modifying the host

Use [29][29] with its original parameters. Denote the old exterior rank by $b_0=2n+33+1711$, the new one by $b=b_0+2$ and put $C=b+1$. Call the two shores $X=\{x_0,x_1\}$ and $D=\{d_0,d_1\}$. Keep the root, $p$ and the four links. Use the same signing. Call the old path $Q$, pools $F_i,S_i$, signed link rows $L_i^s$ and matchings $H_i^s,W_i$ as in 29.

Erase just the four bare edges from $p$ to the distinguished points of $S_i$. Add six pairwise nonadjacent exterior labels with the following bare contacts. A pool entry means **twelve** distinct points from each indicated pool, using mutually disjoint target lists in the special cell. For $S$ use ordinary unallocated positions, for $F$ avoid the reserved positions. Index $j$ ranges over $0,1$.

| New label | Boundary neighbours | Pools |
|---|---|---|
| $e_j$ | $p,x_j$ | $S_{x_{1-j}}, F_{d_0}, F_{d_1}$ |
| $a_j$ | $x_j$ | $F_{x_{1-j}}, F_{d_0}, F_{d_1}$ |
| $t_j$ | $d_0,d_1$ | $F_{x_0}, F_{x_1}$ |

Finally join the twelve $S_{x_1}$ targets of $e_0$ bijectively to the twelve $F_{d_0}$ targets of $e_1$ by twelve new bare edges. Call these the extra matching. Nothing else changes.

Ordinary pool points in the special cell have only their own link as a prescribed neighbour before the deterministic additions. They are jointly independent and have no common neighbour via two deterministic additions, by the distinct shifts in the same cell in 29 §§3–4. The two ends of any extra matching edge have different links and different new neighbours. No common neighbour arises with one prescribed old edge and one addition either, since additions avoid the boundary. Thus these edges really are bare, as are the contacts to the new labels since each displayed neighbourhood is independent. No triangle is lost or gained, so the K₄ and signing claims follow.

In 30's graph $M$ excluding the root and $p$, the contacts $e_0,e_1$ have disjoint neighbourhoods. Each sees its link and the indicated targets. The graph on their union consists of two link stars with twelve leaves each, the extra matching on twelve of the leaves and twelve other vertices, and isolates. Each extra edge gives a pentagon avoiding all links. This calculation works on either sign.

## 2. Safe cap

Let $I$ be the old exterior part of any ambient-safe selection. It was safe in the old exterior. Since at most five boundary labels and six new labels can be chosen, $|I|\le b_0-8$ suffices. We record explicitly the small extension of the range of 29 §5 needed for the rest.

For $|I|\ge b_0-7$, the large classes must be a full shore or a full link triple. The proper-sublist estimate there is at most $n+r+2(d+6)+0.01n<b_0-8$, using $r=n-f-d+11$, $f=n/4$, $d=n/1000$ from 29. In a shore case the estimate is $b_0-9j$ for $j$ outsiders, hence $j=0$. Each omission in the two $F$ pools is an additional loss, so at most seven points in them are missing. In a link case at $i$, the estimate is $b_0-1-9j-4u$ where $j$ counts outsiders to $R_i^*$ and $u$ counts points in the wrong private matching collection. Again $j=0$. By the explicit unspent losses in 29 §2, omissions at $F_i$ and ordinary $S_i$ now cost in addition to this bound. In particular no list of twelve there can be missed. The old estimates apply to $I$ alone, even though the four former contacts to $p$ were removed.

| Old case | Only possible new labels |
|---|---|
| Shore $X$ | $e_0,e_1$ |
| Shore $D$ | $t_0,t_1$ |
| Link $x_i$ | $e_i,a_i$ |
| Link $d_i$ | $t_0,t_1$ |

The old shore argument needed no distinguished point. Each selected own link costs an $F$ point, opposite links cost core losses and at most one of root and $p$ occurs. This pays the shore case with the extra two units.

In a link case $|I|\le b_0-1$. Choosing the link itself costs an unspent pool point, and choosing both opposite links costs the unspent $W_i$ pair. Thus beyond $|I|$ and two new labels we can count at most two unpaid boundary vertices unless the mate, one opposite link and $p$ all occur. The root cannot accompany the two links in that exception, by the root triangle. But at $x_i$ the choice of $p$ loses $e_i$, and at $d_i$ the mate loses both $t$ labels. Hence the total is at most $b_0+3=C$ throughout. This verifies the ambient cap, including selections that are independent on neither side.

## 3. Both signs, without transferring traces

Fix a sign. Every new top must come from an old shore top with both allowed additions, by the table. Conversely all those tops survive. The new targets are outside the corresponding shore support and no old shore support contains both ends of an extra edge. Thus every top meets $Q$, and the old singleton projections onto the outside of each shore remain singletons since the two additions lie in that shore union. Adding the root to any top shows the cap is exact.

Every new link-case near must use both allowed additions and a full old matching near. Conversely, at link $i$ **every** choice of one endpoint per edge of $H_i^s\cup W_i$, together with the enlarged link row, works. The old row contains its own $F_i,S_i$ and no other such pools. Neither the new neighbours nor the extra matching interfere. For $d_0,d_1$ the two rows now share the $t$ labels. All matching endpoints still avoid both rows of their own shore.

For a mixed near use the link case at $x_j$. Omit its mate and the opposite link matched to $x_j$, meaning avoid both their rows. The enlarged row of $x_j$ is disjoint from the mate row and from that retained partner row. Every matching endpoint avoids the mate, and for each matching edge at least one end avoids the partner by independence. This gives a near for the missing pair with exactly $e_j$ of the contacts. The two choices $j=0,1$ give disjoint nears. Indeed the old $X$ rows are disjoint, their private matching collections are disjoint and off both rows, and the new pairs of labels are disjoint. These are both missing pairs on this sign. The argument chooses the partner afresh on the other sign.

Every admissible outside bipartite hit includes $Q$. No matching endpoint can join it, since each sees the ends of a three-edge subpath of $Q$. For any independent row off the repeated anchor choose one endpoint outside the row on each matching edge at that anchor. The resulting near avoids the outside hit and this row. This defeats even the single-row test of 29 §2 on each order regardless of component flips. The overlap on $D$ causes no problem for this argument, which only requires the final row to miss the repeated anchor.

## 4. What still works on the very same exteriors

In all pool choices below take unused, nontarget $F$ points in the special cell. They are jointly independent on both signs and see no path point. Three from every pool meet all tops, nears and lowers by §2. In the order of [Cuts §2](Cuts.md), keep the anchors at $x,z$, put the two path colours at $y,v$, and use $U=W$ of three per pool and $T$ of three different points per pool. Adjacent rows are disjoint. Pairs have an anchor, a pool row or both path colours, and every independent triple and four-set uses a pool row. This is the original direct graph. Seven disjoint fresh pool rows also work for each independence-three site graph, since even a single row meets all three ranks.

After deleting $xv$, write $j$ for the link at $z$. Use $Y=\varnothing$, keep $U=W$ and use a fresh pool row omitting just the pool of $j$ at $V$. This meets all tops and all nears except possibly the link case at $j$. On $X$ take $T=\{e_i\}$ for $j=x_i$. On $D$ take $T=\varnothing$, since a link-case near at $j$ there meets the first anchor through both $t$ labels. These rows pass 35's final-row criterion. On $X$ a zero price is impossible. An independent $V$ off the second anchor misses a matching near there by endpoint choice, and this near also misses the first anchor. This violates $xvt$. Hence the two minima claimed in the theorem are exact.

Finally the old exterior portion of any independent $C$-set in a whole side has size at least $b_0-8$ even by the crude boundary count. In fact it has size at least $b_0-7$ since the side contains a perfect matching on the six boundary labels. By the same estimates a row of twelve unused points per pool meets it. This row gives a common one-vertex extension keeping both old sides induced.

The example is far from saturation. It uses one signing, allows different trace choices on its two signs, and imposes no criticality or live-route conditions. It leaves open whether some order always admits a direct or five-row repair.

[29]: https://github.com/Drefetr/open-math-agents/blob/f7917e77ce120e8e4b208ff219ec6cc8992f7825/RamseyRelative/Parallel/29-packing/Construction.md
[30]: https://github.com/Drefetr/open-math-agents/blob/ae020aa47340256c9c46d8cefe83dbbac252d61c/RamseyRelative/Parallel/30-pentagons/README.md
