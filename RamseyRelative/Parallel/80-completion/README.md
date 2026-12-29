# 80 · Critical bare edges and completion at fixed marks

**Paper results.** At a least failing cap take order $M(C)+1$ and minimize the number of marked edges globally. The unrestricted comparison remains open.

* **Simultaneous diameter on witnesses (§3).** Start even with an all-edge-critical host. One common set of additional bare edges makes every pair in every surviving marked-deletion witness have distance at most two in the enlarged host. Each addition costs a **different old witness** containing just that addition among the new edges. On the original host this gives explicit exceptional rectangles, or at most one exceptional vertex per charge on any surviving witness. A second step covers distances after each erasure. This applies also when one marked component spans.
* **Protected cut (§4).** At a tight separator of fourteen bare vertices between unsignable shores, a matching of at least **15** new crossing bare pairs preserves **any one prescribed deletion witness**. Every submatching works. Without this protection one can add at least **18** disjoint crossing pairs. One may start with all edges critical and keep a specified bare edge critical throughout. The first crossing destroys the cut. Conversely, if one completes subject to keeping one bare edge critical, two anticomplete whole nontrivial marked components require at least **18** common outside neighbours.
* **Moving between choices (§2).** One bare edge above the minimum, the dispensable edges induce a star forest in the bare graph. Every pair of them has a distinct exact joint witness. [Exchanges](Exchanges.md) gives an alternating exchange forcing $2^{C-h}$ distinct traces, a simultaneous distance condition on the remaining slots, and a spanning example attaining the count.

[Verification](Checks.md) separates the Lean lemmas, finite controls and provenance. The proofs use [77, Bridge](../77-synthesis/Bridge.md) and the pinned [37], [38], [61], [63].

## 1. What can move

Write $M(r)=R(3,r+1)-1$, $M(0)=0$. A safe set contains no triangle and no bare edge. Use ambient safety for the rank $\rho(D)$ on a domain $D$. Intrinsic safety in an induced graph implies ambient safety because all its triangle supports persist. Hence we can restrict to the stated order and use $|D|\le M(r)$ for $\rho(D)\le r<C$. Smaller-cap comparison transfers order only. The cap at this order equals $C$, and no good signing exists since one sign with all bare edges would give a triangle-free comparison. By 77 we can take $C\ge11$.

Freeze the marked edge set $P$ of one global minimizer. Every edge of $P$ is supported within $P$. Write $G_B=P\cup B$ on the same labels. Call $B$ feasible if it is disjoint from $P$, no triangle uses $B$, and the cap is at most $C$. The first two tests already preserve $K_4$-freeness. Subject to those tests, the cap condition says exactly that $B$ hits every triangle-free $(C+1)$-set of $P$ by an internal pair. Deleting bare edges preserves the triangle tests. Adding jointly legal bare pairs preserves the cap. The interval between nested feasible sets is feasible.

For a marked edge $e=xy$, let $\mathcal W_e(B)$ consist of **all** intrinsic safe $(C+1)$-sets after erasing $e$. The triangles lost are exactly those on $e$. The new bare edges are precisely the other sides of those triangles supported only there. Both lists depend on $P$ alone. Global minimality forces a witness, as the marked count falls. Each witness contains $x,y$ and a nonempty set of common neighbours, all with both spokes originally thick (in at least two triangles). It has no other old triangle and no old bare pair. Dropping either endpoint leaves a top of $G_B$, so the edited cap is exactly $C+1$.

For $d\in B$, define $\mathcal W_d(B)$ by erasing $d$. Its members are precisely the triangle-free $(C+1)$-sets whose exact bare support (all internal pairs belonging to $B$) is $\{d\}$. This family can be empty. For $B^-\subseteq B^+$ feasible and **every** $i\in P\cup B^-$,
$$
 \mathcal W_i(B^+)=
 \{W\in\mathcal W_i(B^-): \tbinom W2\cap (B^+\setminus B^-)=\varnothing\}. \tag{1}
$$
Indeed the triangle and newly bare tests are unchanged by the added pairs. The upper witnesses give simultaneous old witnesses, with the same tips, top exchanges and intrinsic two-endpoint remainders. A previously critical bare $d$ becomes dispensable exactly when the added pairs hit its entire family. For several erasures $D\subseteq B^-$ one must hit every triangle-free $(C+1)$-set with support contained in $D$, including nonsingleton supports. The same test works for an exchange $B'=(B\setminus D)\cup F$ even if $B\cup F$ is illegal, provided the final triangle tests pass.

### Endpoint ledger

| Choice | What follows |
|---|---|
| Any feasible $B$ | All marked deletions are critical. The marked part of 61 §§1–2, the conditional exchange tests of §3 and the separator and row arguments of §4 apply. Use individual bare witnesses only where they exist. All of 63 Cuts §§1–2 applies under its stated cut and rank hypotheses, with the strengthening in 77. |
| Inclusion-minimal at fixed $P$ | Every bare edge has a witness by (1) and downward preservation of the triangle tests. All the criticality uses of 61 apply. |
| Inclusion-maximal at fixed $P$ | Exactly diameter at most two. A missing pair with no common neighbour can be added alone, and any larger feasible set permits a first addition. Thus 63 Cuts §§3–4 applies, including the 19-point overlap. |
| Least or greatest bare **count** over all minimum-marked hosts | These imply the respective inclusion properties. Only the corresponding count comparison can be used against a different feasible host of equal marked count. At fixed $P$ a size optimum within that family suffices for comparisons restricted to it. |

The extension clique, tip criterion and degree-two exchange graph of 61 need only the cap and the indicated traces. In its counts of realized arcs and distinct traces use **only critical edges** in every count, including the degree and the counts of compulsory edges. Compulsory tips may increase on passage up the interval. The two distinct nears in the leaf application of 61 §3 use the corresponding two bare witnesses. At a tight bare cut, the $f_A,f_B$ equalities of 61 §4 apply to each witnessed incidence in the host supplying the witness. The top hits, row intersections, independence of the separator and the replacement forcing $\rho(B_{\rm shore}\cup Z)\ge b+2$ need no bare optimum.

**A common count.** In a nested pair let $J$ consist of $P$ and the bare edges critical at the upper endpoint (necessarily old). Choose one upper witness $W_{ij}$ for each $ij\in J$. Let $p$ count bare edges of $J$ and those marked edges for which the chosen witness uses all common neighbours. Then the same choices give at least
$$
 p+\left\lceil (|J|-p)/3\right\rceil
$$
different traces $T_{ij}=W_{ij}\setminus\{i,j\}$ simultaneously in both hosts. Indeed $T_{ij}$ is intrinsically safe even off both endpoints, since in the edited host an edge of the trace must have a support outside the witness. In the lower host its one-point extensions are a clique, since two nonadjacent extensions could be taken together. There are at most three. For a bare edge there is no third extension, and for an all-tip witness a third extension would already be in the trace. The common-neighbour list of a marked pair is fixed by $P$. Thus the $p$ traces are exclusive and each other trace represents at most three edges.

Likewise at a vertex $v$ use $d=d_J(v)$, and let $p_1$ count incident exclusive edges as above, $p_2$ the same count omitting singleton-tip marked edges. In the common family of tops there are at least $p_i+\lceil(d-p_i)/2\rceil$ containing $v$ for $i=1$ and that many missing $v$ for $i=2$. For containing tops, two different exchanges removing $v$ use the same trace. For missing tops, each removal enabling $v$ must lie in every obstruction upon adjoining $v$, leaving at most two choices, and only one for a bare pair or multiple distinct tip triangles. This proves the counts directly using the two tops from each $W_{ij}$. No count of noncritical bare edges is needed.

Deleting bare pairs increases ranks weakly, and adding them decreases ranks weakly. For nested hosts the rank on a given domain stays unchanged exactly when some lower top there avoids all the additions. A cut persists upwards exactly when there is no new pair between the shores. The marked components and unsignability of a given domain are fixed by $P$. In particular at a tight fourteen-cut, feasible bare deletions preserve the cut and both ranks, since they can only increase and already sum to $C$. One can therefore descend to an inclusion-minimal $B^-$ there.

Any sequence passing the feasibility tests may use the same $P$. This gives no connectivity assertion. Even for $P=\varnothing$, order five and cap two, all feasible graphs are pentagons. Each degree is at most two by neighbourhood independence and at least two since three non-neighbours would have to form a triangle. Distinct pentagons cannot be connected by single additions, deletions or one-for-one exchanges through feasible graphs, by regularity. This example concerns the move rule only. A trial erasure of a mark leaves the fixed family and always uses fresh markings.

## 2. The cost of losing criticality

Let $m$ be the minimum feasible bare size at fixed $P$. The argument works also with the global secondary minimum when the displayed sizes are relative to it. At size $m+t$, $t\ge1$, let $D$ be all individually dispensable bare edges, $d=|D|$. Record the exact bare supports contained in $D$ of triangle-free $(C+1)$-sets. They all have size at least two. Every $(t+1)$-subset of $D$ contains a recorded support, since otherwise deleting that subset beats $m$.

**At $t=1$ every two distinct edges of $D$ form an exact support.** This requires $\binom d2$ different sets. Any third bare edge between their endpoints would be in the same support, impossible. Hence the induced bare graph on the endpoints of $D$ has precisely the edges of $D$, with no path of three edges on four distinct vertices. It is triangle-free, so every component is a star. There is no exclusion here of individual marked edges between the endpoints. Deleting any one member of $D$ gives a minimum, with each pair witness becoming a single-edge witness for the other member.

For example start at $m$ and add a missing pair $f$ at distance greater than two. It belongs to $D$. All old edges made dispensable are in this same induced star forest with $f$, and each of their old single-edge witnesses contains $f$. For a star of $s$ edges in $D$ at the upper host, dropping its centre from the joint witnesses gives $\binom s2$ distinct tops there. Each meets the leaf set in exactly its specified two leaves.

More generally write $d=tq+r$, $0\le r<t$. The number of different inclusion-minimal recorded supports is at least
$$
 (t-r)\binom q2+r\binom{q+1}2 . \tag{2}
$$
Choose one pair in each minimal support, giving a graph on $D$ of independence at most $t$. If it has $l$ edges, the vertices preceding all their neighbours in a uniform random order are independent. Thus $t\ge\sum_i 1/(d_i+1)$ for its degrees $d_i$. For $q>0$ use $1/(d_i+1)\ge(2q-d_i)/(q(q+1))$ by $(d_i-q)(d_i-q+1)\ge0$. This gives $l\ge qd-tq(q+1)/2$, as required. At $q=0$ the bound is zero. Each support needs a different witness after deleting $D$.

## 3. Simultaneous distance control

Call a pair **far** in a graph if it is absent and has no common neighbour there. Use ordinary ambient distance, allowing intermediates outside the set under discussion.

### The finite selection lemma

Given a finite family $\mathcal W$ of sets and a finite nonempty downward-closed collection of allowed edge sets, choose $F$ maximizing the number of members of $\mathcal W$ hit by an internal pair, then minimizing $|F|$. The following two conclusions hold together.

1. Every $f\in F$ has a **distinct** $W_f\in\mathcal W$ containing $f$ and no other pair of $F$. Otherwise discard $f$.
2. No unhit $W$ contains a pair that can be added to $F$ within the collection. Otherwise the first objective improves.

[Completion80](Completion80.lean) uses inclusion for both comparisons, which is sufficient. For unhit sets $\mathcal U$ this gives $|F|\le|\mathcal W|-|\mathcal U|$. Count vertex sets once even when they witness several deletions.

### One marked edge, with optional bare erasures

Let $H=G-e-D$ where $e$ is marked and $D$ is **any** set of bare edges. Recompute the full family $\mathcal W$ of intrinsic safe $(C+1)$-sets of $H$. Equivalently start with the surviving triangles and newly bare sides specified in §1 and impose only the bare tests in $B\setminus D$. This may admit sets missing an endpoint of $e$. A trial set $F$ of absent pairs is allowed if no triangle of $H+F$ uses a new pair. Then all of $F$ is bare. The cap test is exactly hitting $\mathcal W$, even if $S(H)>C+1$, by heredity of safety. A full hit would give a $K_4$-free descent in marks, so **every** allowed $F$ leaves an unhit set.

Any matching of far pairs is allowed, as a triangle cannot use two of them. Apply the lemma just to matchings. For each unhit $W$ every far pair of $H$ in $W$ meets a used endpoint in $W$. There is at most one such endpoint per chosen edge. These exceptional vertices inject into the distinct $W_f$ by their matched edges. Thus some $W$ has its graph of far pairs covered by at most $|\mathcal W|-1$ vertices. In particular, if **every** $W$ needs at least $s$ cover vertices there must be at least $s+1$ different witnesses. This test applies also to pairs restricted to a chosen domain.

Now optimize over the collection of all jointly legal additions. For the selected $F$ the lemma gives distance at most two in $H+F$ on every unhit $W$. For the original distances define
$$
 I_z=N_F(z)\cap W,\qquad J_z=N_H(z)\cap W.
$$
Every far pair of $H$ inside $W$ lies in
$$
 \bigcup_{z\notin W}\left((I_z\times J_z)\ \cup\ \binom{I_z}{2}\right),       \tag{3}
$$
reading products as unordered pairs. A length-two path repairing it uses a new edge and has outside centre since $W$ avoids $F$. Each incidence in the $I_z$ charges a different $W_f$, even across centres. In particular the union of the $I_z$ is an exceptional vertex cover. The intersection of **all** witnesses already has pairwise distance at most two in $H$, since one far pair there would hit everything.

### A common choice before the erasures

Now start with any feasible $G=G_{B^-}$, in particular an inclusion-minimal one. Use the union $\mathcal W=\bigcup_{e\in P}\mathcal W_e(B^-)$ and allow all additions forming no triangle over **$G$**. Apply the same lemma. At $G^*=G+F$, every $e$ retains witnesses by (1) and global minimality. Within each surviving witness all pairs have distance at most two in $G^*$, with (3) on $G$ and a **single collection** of private charges for every edge tested. The upper endpoint here need not be inclusion-maximal among all feasible bare sets. One can continue to such a completion and retain a nonempty subfamily for each $e$.

To control distances in $G-e$, for each $e=xy$ separately repeat the selection on $G^*-e$ using its full witness family, with no bare erasures. Each second addition has a private witness there. Its ends are far in $G^*-e$ but at distance at most two in $G^*$ by the common choice. It cannot be $e$, which still has a common neighbour. Thus the lost path uses $e$, so each second addition is incident to $x$ or $y$. This locates exactly where the extra test is needed, even for many tips. The second charges avoid all of $F$, so are disjoint from the first charges. They need only be distinct **within each second test**. Formula (3) on $G-e$ applies to the union of the first additions and this one second set of additions. For each $e$ at least one old witness survives both stages.

Across an original cut $A,Z,B_{\rm shore}$ the pairs from any such surviving $W$ on opposite shores therefore lie in the original separator rectangles or in (3), using the specified original graph for distances. The argument never requires a cut in the enlarged graph. Another bound independent of witnesses holds on the entire original host. The far row $R(x)$ is anticomplete to the safe $N(x)$, so $\rho(R(x))\le C-d(x)$ and $|R(x)|\le M(C-d(x))$ for $d(x)>0$. In particular at degree $C$ even an all-critical choice has a complete distance-two row.

## 4. Keeping bare witnesses

**Protected completion.** Choose any set $D$ of critical bare edges and take an inclusion-maximal feasible enlargement in which every $d\in D$ remains critical. In that enlargement define $K_d$ as the intersection of all its $d$-witnesses. Every far pair lies in some $\binom{K_d}2$. Otherwise it could be added while retaining at least one witness for each $d$, by (1). One may instead prescribe a particular witness for each $d$, obtaining the same conclusion with those witnesses in place of $K_d$. The witnesses from different bare edges are distinct, by exact support. This also works with all the bare edges of an inclusion-minimal lower host protected.

For $D=\{d\}$ and any surviving $W_d$, every vertex outside $W_d$ has distance at most two to all vertices. Consider two anticomplete whole nontrivial marked components $U,V$ **in this enlargement**. Each is unsignable by minimum marks. Indeed a good signing there would let us delete one sign and make the other bare, paying every lost triangle. Each needs at least six vertex colours by the pentagon signing of 63 §3. Since $W_d$ contains no triangle, $U\setminus W_d$ contains a triangle. Otherwise colouring edges within its two triangle-free parts one sign and across them the other would sign $U$. Each vertex of this triangle reaches all of $V$ through common outside neighbours, each giving an independent row in $V$ by bareness. At least six rows are needed per vertex. The three sets of centres are disjoint since the contacts to $U$ are bare. This proves **18**. The same proof works for unsignable shores when all separator incidences are bare. For unrestricted completion 63 obtains 19 using the whole odd link cycle.

### A matching on the original fourteen-cut

Suppose $A,Z,B$ is a partition, $A,B$ anticomplete and unsignable, $|Z|=14$, all incidences at $Z$ bare. Here $B$ denotes the second shore. By [77 §4](../77-synthesis/Bridge.md) the actual ranks $a,b$ sum to $C$, both are at least 11, and after naming the deficient shore $A$,
$$
 |A|=M(a)-1,\qquad |B|=M(b).
$$
Using $M(10)\ge45$ and the iterated step of 77 gives
$M(r)\ge4r+5+\lfloor(r-10)/3\rfloor\ge 13r/3+1$ for $r\ge10$.

**Theorem.** For any set $S$ with $|S\cap A|\le a+1$ and $|S\cap B|\le b+1$, the bipartite graph of far pairs across $A,B$ excluding pairs internal to $S$ has matching number at least 15. Any one old deletion witness qualifies, by dropping either endpoint to get an old top. A single $S$ can also protect several witnesses if it contains their union and meets the bounds.

**Proof.** Take any vertex cover paying $x$ vertices in $A$ and $y$ in $B$, leaving $u,v$ respectively. Every remaining cross pair except those internal to $S$ has a common neighbour in $Z$. The 14 rectangles have factors of sizes at most $a,b$ by neighbourhood safety. If $v\ge3b+2$, each remaining point of $A$ outside $S$ needs at least four rows. Even a point in $S$ needs at least three since $v-(b+1)>2b$. Counting incidences gives
$$
 4u\le14a+|S\cap A|\le15a+1.
$$
Likewise $u\ge3a+2$ gives $4v\le15b+1$. If $v\ge4b+2$ the first count improves to $5u\le15a+1$.

If both first thresholds hold, $x\ge 13a/3-(15a+1)/4$ and $y\ge 13b/3+1-(15b+1)/4$, so $x\ge7$, $y\ge8$. At $v\le3b+1$ already $y\ge15$, and at $u\le3a$ already $x\ge15$. The only remaining case $u=3a+1$ gives $x\ge14$. If $y=0$ then $v\ge4b+2$ and $5u\le15a+1$ is impossible. This proves the cover bound, also checked as `fourteen_cover`. Bipartite matching-cover duality as in [63 §1][63] finishes the proof.

Add this matching or any submatching. No triangle is created and (1) keeps every designated witness inside $S$. Both original shore ranks and the old separator rows stay unchanged because only crossing edges were added. There are at least $2^{15}$ distinct feasible bare sets over the same $P$ sharing the protected witness. A maximal completion preserving a critical bare edge therefore cannot be assumed to exhibit the original fourteen-cut.

**Without protection there are at least 18 disjoint far crossing pairs.** Now $v>3b$ implies $4u\le14a$, and $v>4b$ implies $5u\le14a$, with the corresponding bounds on $v$ obtained by swapping shores and variables. If $u>3a,v>3b$ the first counts give $x\ge10,y\ge11$. If $u\le3a$ and $x+y\le17$, then $x\ge15$ forces $y\le2$ and $v>4b$. Hence $x\ge(13/3-14/5)a$, which gives 18 for $a\ge12$. At $a=11$, $u\le30$ and $|A|\ge48$ also give 18. The case $v\le3b$ works the same way with the extra unit in $|B|$. This is the arithmetic lemma `unprotected_cover`. These 18 additions may destroy bare criticality. They leave a simultaneous family of old witnesses for all marked edges by (1).

## 5. Comparison consequence and hand-off to 94

A full hit in §3, or the slot test in [Exchanges](Exchanges.md), excludes that configuration at first failure by a strict marked descent. In particular one may keep the critical lower host for all order arguments and ask for the simultaneous witnesses of §3 on that host. In a surviving witness its far pairs must have the charged cover (3). At a tight bare cut, §4 supplies many crossing choices even after protecting a specified witness. Neither assertion forces a full hit.

**First unresolved implication.** In a spanning unsignable marked component, must some marked erasure and choice of sacrificed bare edges admit a jointly legal hit of the complete recomputed family? No such implication is proved. For 94, test the private charges against the same surviving tops from (1). In a cut, keep the original rows and split witnesses by their selected separator subset before testing which of the 15 crossing pairs can hit them. Avoid transporting anticompleteness after adding the matching or assuming every old bare edge is still critical.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[38]: https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/README.md
[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/README.md
[63]: https://github.com/Drefetr/open-math-agents/blob/d14140d844702593c9aad92b248ca8e4cbdc2b38/RamseyRelative/Parallel/63-cuts/Cuts.md
