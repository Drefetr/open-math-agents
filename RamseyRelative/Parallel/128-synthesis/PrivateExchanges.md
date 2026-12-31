# Edge-disjoint certificates with private exchanges in one near-maximum per batch

[ExteriorPacking](ExteriorPacking.md) keeps a prescribed base but permits heavy reuse of its internal edges. Here the base can change between batches. This removes **all** edge reuse, including those internal edges. The construction also makes the exchanges private, so the same large safe set admits all the independent choices within its batch.

Let $G$ be four-clique-free of order $n>M(C)$ at the least failing cap $C$. Throughout, conflicts mean the bare edges and triangles of $G$. A safe set contains no conflict. Write $l=\log C$. We use neighbourhood safety, hence maximum degree at most $C$, and $n=\Theta(C^2/l)$ by [Ramsey growth](RankLoss.md) and smaller-cap comparison off a closed neighbourhood. We do not need maximum order or a mark tie-break.

## 1. Statement

A record has an exterior conflict $P$. For each $x\in P$ choose a nonempty blocker $B_x$ outside $P$, meaning $\{x\}\cup B_x$ is a conflict. Impose the following rules.

* The $B_x$ are disjoint and their union is safe.
* Each $x$ has no neighbour in any $B_y$ for $y\ne x$ in $P$.

The support is $P\cup\bigcup_{x\in P} B_x$, of order at most nine. A batch consists of $w$ records on disjoint mutually anticomplete supports. Across batches require that **no unordered pair of vertices occurs together in two record supports**, even if it is a nonedge. Each vertex can appear in at most $b$ exterior conflicts. There is no prescribed vertex partition into exterior and base across batches.

For all sufficiently large $C$, positive integers $b,w$ and **any inclusion-maximal packing of whole batches**, the number $y$ of vertices used fewer than $b$ times in exterior conflicts satisfies
$$
      \boxed{\displaystyle y\le L+\sqrt{36nbL},\qquad
            L=K C^{9/5}+9w(C+1)}                                    \tag{1}
$$
for an absolute $K$. No repetition is allowed for any edge of any of the cliques in the certificates. In particular any one choice of two different $x,y\in P$ and one point of each of $B_x,B_y$ yields edge-disjoint paths across the packing with distinct unordered terminal pairs.

Put $w=\lfloor C^{4/5}\rfloor$ and $b=\lfloor C^{1/5-\epsilon}\rfloor$ for fixed $0<\epsilon<1/5$. Then all but $O(n C^{-\epsilon/2}\sqrt l)$ vertices reach capacity, giving $\Omega(nb)$ records. Moreover each batch has one common safe base of size
$$
                           C-O(C^{9/10}\sqrt l)                      \tag{2}
$$
containing its blockers and missing its exterior cliques. From each exterior clique independently choose **any proper subset**. Insert all chosen points, dropping just one arbitrary point of each corresponding blocker. Every resulting set is safe and has the same size as the base. In particular this gives at least $3^w$ distinct choices on one common remainder. Section 4 gives the exact smaller-cap test including when the required padding does not exist.

## 2. A private conflict inside any large region

The finite ingredient only needs safe cap $C$. Let $Y$ have at least $K C^{9/5}$ vertices. Take any safe $S$ of size at most $C$ and at least $K C^{9/5}-C$ candidates outside $S$ with prescribed blockers $B_x\subseteq S$. Then among the candidates there is an exterior conflict with the two privacy rules of Section 1. To obtain a record entirely in $Y$, simply choose an inclusion-maximal safe subset $S$ of $Y$ and use $Y-S$ as candidates. Every candidate has a blocker by maximality with conflicts frozen in $G$.

**Proof.** Put $D=s=\lceil C^{1/5}\rceil$. Discard candidates having more than $D$ neighbours in $S$. The total incidence is at most $C^2$, so the remaining set $X$ has order $N\ge(K-2) C^{9/5}$ for large $C$. For $i\in S$ put
$$
        V_i=N_G(i)\cap X,\qquad A_i=\{x\in X:i\in B_x\}.
$$
Mark for this argument all edges in $G[V_i]$ incident to $A_i$, over all $i$. Call these edges covered. A bare edge in $X$ cannot be covered. Any conflict with no covered edge is a record. Indeed its vertices form a clique, so an adjacency from one of them to another's blocker would cover their edge. In particular no two of them share a blocker point. The union of blockers lies in $S$.

Suppose every conflict in $X$ contains a covered edge. We only need to find more than $C$ points avoiding those edges. Apply the finite weight updates of [SharedHistory, Sections 2–3](SharedHistory.md#2-finite-setup) with active sets $A_i$, passive sets $V_i-A_i$, active membership bound two and total membership bound $D$. The order of the ambient graph and the independence estimate of its Section 4 play no part. The outputs are nonnegative weights $w_x$ of mean one, with
$$
 \max_x w_x\le e(2D(s+1+\lceil8\log C\rceil))^2\le K_0 C^{4/5},
 \qquad
 \mathbb E\sum_{xy\ {\rm covered}} w_xw_y\le 8e^2 CN/s .             \tag{3}
$$
The bound on weights is below $C$ for sufficiently large $C$ as required there. Each $V_i$ has at most $C$ vertices and is triangle-free. The factor two in the cost comes from the two possible points of a blocker. In particular the cost is proportional to the **active** incidence count even though a cross contact can be passive.

For clarity, the cost estimate works by removing from the active users, as classes, heavy intersections with earlier selected independent classes. With active mass $Z$ left, each prior class now contains at most $Z/4$ of that mass. Next peel active neighbourhoods of mass above $Z/s$ at pivots anywhere in $V_i$. With probability $1-1/(2D)$ keep the active remainder and all passive users, otherwise keep just a uniformly chosen removed class if one exists. Divide retained weights by the corresponding retention probabilities. A pair never selected in a common class has expected product with this restriction at most $(1-1/(2D))^{-D}\le e$, since joint retention without a shared class requires the ordinary outcome. Each point has at most two earlier classes, so at least half the mass $Z$ is fresh relative to that point. Hence $\mathbb E[Z\,w(V_i\text{ remaining after the first removals})]\le2e|A_i||V_i|$. Charging each covered edge at its last covering step costs at most $4e^2|A_i||V_i|/s$ per index including later rescalings, which gives (3).

Choose $K_1\ge\max(K_0,16e^2)$, and sample independently given the weights with probabilities $\rho w_x$, $\rho=1/(K_1 C^{4/5})$. Delete one endpoint per sampled covered edge. The expected surviving order is at least
$$
                 \rho N-8e^2\rho^2 CN/s\ge \rho N/2>C
$$
for $K>2+2K_1$. This contradiction proves the assertion using just the cap. If a step has no class, the nonordinary outcome keeps nobody in that step.

## 3. Paying for globally distinct pairs

On the $y$ unsaturated vertices put an auxiliary edge for every pair sharing a previous record support. There are at most $nb/2$ records, each spending at most $36$ pairs. The random-order independent set bound gives an independent subset of size at least
$$
                          y^2/(y+36nb).
$$
Indeed keep each vertex preceding all its neighbours and use Cauchy–Schwarz. If this quantity reaches $L$, find a record in that subset by Section 2. Remove the closed neighbourhoods of all its support points, costing at most $9(C+1)$, and continue up to $w$ records. They form one more permitted batch. No previous pair is reused, even internally in a new blocker or with the roles reversed. This contradicts maximality, giving (1) by the quadratic inequality. When $y=0$ the bound is immediate.

The new records use only unsaturated vertices, even as blocker points. Thus one can alternatively stop counting a point at capacity $b$ **in any role**. In that variant (1) bounds the number not saturated in total appearances, without guaranteeing saturation specifically on exterior cliques.

## 4. One simultaneous return

Let $R$ be all the support points of one batch, $B$ all its blocker points and $p=|B|$. Write $z=|N_G[R]|$. Off this closed neighbourhood take an intrinsic maximum $U$. Then $U$ is safe in $G$ and anticomplete to all of $R$. The common base is $U\cup B$. For any allowed choices, the remaining blocker points are safe, and the chosen exterior points are safe because the only conflict within a bare pair or a triangle is the whole clique. The only possible mixed conflicts at a chosen point are within its own blocker together with that point. Dropping any one blocker point prevents these. This uses the actual nonadjacencies and the original supports. It holds simultaneously for all choices without changing $U$.

In particular $|U|\le C-p$. For any $p\le j\le C$ with
$$
                           z<n-M(C-j),                              \tag{4}
$$
smaller-cap comparison forces $|U|>C-j$, giving deficit less than $j-p$ throughout the family. At $j=p$ this is an outright reduction. In general $z\le9w(C+1)$ and $n-M(C-j)>M(j)$ by disjoint union. Thus for $w=\lfloor C^{4/5}\rfloor$ one can take $j=\lceil K_2 C^{9/10}\sqrt{\log C}\rceil$ with a sufficiently large constant by [Ramsey growth](RankLoss.md). This gives (2).

Even for multiple batches the same argument applies to any subcollection of records with disjoint mutually anticomplete supports, with the bill computed on their **union**. No independence of separately found completions is assumed.

### Charging only actual failures of the exchanges

There is a second test which leaves the neighbours in place. Write $R_i$ for the record supports, $p_i$ for their blocker counts, $r=|R|$ and $D_j=n-M(C-j)$. For an exterior set $U\subseteq V(G)-R$ safe in $G$, put
$$
 \lambda_i(U)=p_i-\max\{|Q|:Q\subseteq R_i,\ U\cup Q\text{ safe in }G\}.
$$
The local rank is exactly $p_i$ by the disjoint conflicts $\{x\}\cup B_x$ and the safe blocker union. Its full choices are exactly the exchanges above, since one point must be omitted per conflict and at least one point of $P$ must be omitted. Thus $0\le\lambda_i\le p_i\le6$. The best extension of $U$ adds exactly $p-\sum_i\lambda_i(U)$ points. Every crossing conflict meets just one record by anticompleteness.

Fix $1\le j\le p\le C$ and $d=p-j+1$. Every safe exterior $U$ of size $C-j+1$ has total loss at least $d$. Inside each such $U$ take all inclusion-minimal subsets $W$ with total loss at least $d$, forming a family $\mathcal W_j$ over all these selections. Then
$$
 \boxed{\quad |W|\le54d,\qquad
   54d\,\nu(\mathcal W_j)\ \ge\ \tau(\mathcal W_j)\ \ge\ D_j-r .\quad}       \tag{5}
$$
Here $\nu$ counts disjoint subsets and $\tau$ is the minimum number of exterior points meeting them all.

Indeed choose at most $d$ positive-loss records accounting for at least $d$ loss on $W$. For each, project every crossing conflict in $W\cup R_i$ onto $R_i$. Keep one actual conflict per distinct projection. Its outside part costs at most two points for a singleton projection and one for a pair. The total per record is at most $2\cdot9+\binom92=54$. Keeping just these outside parts preserves every local incompatibility on the chosen records. Minimality gives the size bound. Each positive-loss record needs at least two distinct projections, since any prescribed single local point can be omitted in some full choice. Different projections may use the same outside point.

If $Y$ hits the family, an intrinsic safe set of size $C-j+1$ after deleting $R\cup Y$ would be safe in $G$ and contain a missed member. Hence smaller-cap comparison forces $r+|Y|\ge D_j$. The union of a maximal disjoint packing hits the family, proving (5). In fact, after **any** exterior deletion of size below $D_j-r$, the next member can be extracted inside a selection intrinsically safe in the remaining graph, by the same comparison.

At $j=p$ this forces $\Omega(w^2/\log w)$ disjoint obstructions to full return for growing $w$, since $D_p>M(p)$, $p\ge2w$ and $r\le9w$. At $j=\lceil p/2\rceil$ it forces $\Omega(w/\log w)$ disjoint obstructions, each disabling full return on at least $\lceil d/6\rceil$ records **in one selection**. The different members need not share an ambient selection. These conclusions also apply to any subbatch with its own support and prices. The open step is to find a common hitting set cheaper than $D_j-r$ for some subbatch and depth.

## 5. Retaining witnesses on prescribed maxima

Fix $a\ge1$ prescribed maxima $T_1,\ldots,T_a$, allowing coincidences. For each $x$ outside their union prescribe **any one whole blocker** $B_{x,j}$ in each $T_j$. These exist by maximality. There is a version in which every batch also has the following property. Each exterior point $x$ has no neighbour in any $B_{y,j}$ for another exterior point $y$ of the batch. In particular these prescribed lists are disjoint across different exterior points. All record supports avoid every $T_j$. For each $j$, every one of the equal-size exchanges therefore forces a different omitted point of $T_j$ for each outsider inserted, from its actual prescribed blocker. The extra witnesses on the prescribed maxima are annotations. They may recur between batches. Global nonrepetition still applies to every pair in the new record supports.

Here are parameters and the changes to the proof. Put
$$
     k=2(a+1),\qquad \delta=1/(2k+1),\qquad
     w=\lfloor C^{1-2\delta}\rfloor,\qquad b=\lfloor C^{\delta-\epsilon}\rfloor,
                  \quad 0<\epsilon<\delta .
$$
All but $O_a(n C^{-\epsilon/2}\sqrt{\log C})$ vertices reach exterior capacity. The common base deficit is $O_a(C^{1-\delta}\sqrt{\log C})$.

First exclude the prescribed maxima and all points with more than $C^\delta$ neighbours in their union. This costs $O_a(C^{2-\delta})$ candidates by degree counting. Work only on the rest. In Section 2 now nominate the points of the new blocker and all the prescribed blockers. Each user has at most $k$ active memberships and, after discarding candidates with more than $C^\delta$ neighbours in the new local base, at most $D=2\lceil C^\delta\rceil$ total memberships. The local discard costs at most $C^{2-\delta}$. Use $s=\lceil C^\delta\rceil$. The weight bound is $O_a(C^{2k\delta})=O_a(C^{1-\delta})$ and the cost bound is $4e^2 k CN/s$ by the same finite calculation. Sampling at a sufficiently small constant times $C^{-1+\delta}$ thus works on a region of size at least $K_a C^{2-\delta}$, and produces privacy for all nominations within the record.

After each record, in addition to the closed neighbourhood removal, exclude future candidates adjacent to any of its prescribed points. Also exclude candidates whose prescriptions contain any neighbour of a current exterior point. The latter costs at most $3C^{1+\delta}$ since each current exterior point has at most $C^\delta$ neighbours in the prescribed union and each of these can be named by at most $C$ candidates. Thus the per-record cost is $O_a(C^{1+\delta})$. The independent subset threshold in Section 3 is now $O_a(C^{2-\delta}+wC^{1+\delta})=O_a(C^{2-\delta})$. Substitution in (1) proves the stated count including the initial exclusions. The padding estimate follows as in Section 4.

## 6. Scope

The base in (2) qualifies for the deficit range of ExteriorPacking at large $C$, but is chosen after the records. This does not give nonrepetition of every internal edge for one prescribed maximum. It also leaves the closed neighbourhood bill in (4) uncontrolled at $j=p$. For comparison, the packing and padding bounds also hold on triangle-free Ramsey extremizers using the non-strict disjoint-union estimate for order differences. A proof of strict comparison still needs to exploit the marked structure or another source of gain.

[Checks](private_exchanges.py) test the mixed-contact rule, simultaneous choices and spent-pair accounting. This is a paper proof.
