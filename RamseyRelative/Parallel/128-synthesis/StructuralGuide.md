# Structural results after the signing experiments

**Status after the smaller-cap experiments.** The general comparison remains open. The follow-ups are symbolic paper proofs with local computations. They establish no new order threshold or general Lean theorem. [Bridge128.lean](Bridge128.lean) covers the earlier conditional mixed-matching argument. [Checks](Checks.md) records the original evidence. The [counterexample guide](RegressionGuide.md) lists the scope of the negative results.

## The common hypothesis and the two ways to finish

Work with one finite simple $K_4$-free graph $G$. A mark is an edge on a triangle. A safe selection contains neither a bare edge nor a triangle. Write $M(c)=R(3,c+1)-1$, $M(0)=0$ and $\Delta_d(C)=M(C)-M(C-d)$. At the least failing cap $C$ take order $M(C)+1$, safe rank at most $C$, and globally minimize marks at that cap and order. The smaller-cap comparison applies to every $K_4$-free graph of intrinsic rank below $C$.

* **Smaller cap.** A construction at cap $C-d$ for $1\le d\le C$ can lose at most $\Delta_d(C)$ vertices net. Its order would still exceed $M(C-d)$. For pure deletion, every vertex set of at most that size leaves intrinsic rank at least $C-d+1$.
* **Same order.** A construction at cap at most $C$ retaining at least the original order and strictly fewer marks contradicts minimality. Restrict excess order by induced deletion. New contacts must preserve $K_4$-freeness and the cap.

Forbidding selected points while keeping witnesses uses **ambient** rank. Physically deleting points uses **intrinsic** rank, which can be smaller because a surviving pair loses its last tip. A set safe after induced deletion was already safe before it. The converse fails even for a triangle with one tip removed. Fix the host for each calculation. Simultaneous rows must work in one output, while a certificate used only to prove a return may depend on the actual exterior selection.

## Two smaller-cap results to retain

Both use actual conflicts in one graph and charge a whole drop $1\le d<C$ against $\Delta_d(C)$. They answer different questions. Successive returns allow later pivots to be chosen after previous blocks disappear. The survivor graph preserves the other points of a specified top while removing blocks. Failure of either test leaves other reductions open.

### Successive returns and cumulative savings

In the current remainder $W$ price a pivot $v$ by $q_W(v)=1+$ the number of its original bare neighbours still present $+$ the minimum vertex cover size of its surviving triangle link. Remove that block and restore pivots in reverse. Prices use frozen conflicts, even if a pair has just lost its last supporting tip.

With $k\ge2$ returns left, let $N,\mu$ be the size and mean price of the current pool. A cheapest pivot costs $q$, its block removes $m$ pool points, and the surviving pool has new mean $\mu'$. Let $L$ be the sum of prices above $q$ on removed pool points plus the total price drop on surviving pool points. For $m<N$,
$$
 k\mu=q+(k-1)\mu'+g,\qquad
 g=\frac{(N-km)(\mu-q)+(k-1)L}{N-m}.
$$
The identity is exact. Nonnegative gain requires a step condition, for example $km\le N$ or $\mu=q$. With one return left the gain is $\mu-q$. For any seed deletion of size $y\le\Delta_d(C)$ start with at least $B_0=\Delta_d(C)+1-y$ pool points. Under the [stopping rule in section 2](SuccessiveReturns.md), a first failure requires $d\mu_0\ge B_0+\sum g$. This permits charging shared savings without requiring intermediate drops to pay. See the [checks](successive_returns.py).

### Exact survivors on a fixed top

Let $T$ be a safe $C$-set, $B\subset T$ the retained points and $b=|B|=C-d$. For outsider $w$, let $F_w$ contain its bare neighbours in $T$ and both ends of every top edge supported by $w$. Keep candidates with $F_w\subseteq B$. In $J_B$ join candidates $w,z$ when some $i\in T-B$ forms a triangle with them. Then
$$
 \text{maximum surviving outsiders for this block test}=\alpha(J_B).
$$
Two joined outsiders cannot both survive. Conversely one independent set supplies simultaneous blocks by deleting all other outsiders with the returned pivots. Thus $\alpha(J_B)>M(b)-b$ pays. This is exact for the block test, with no obligation to use the same blocks for different $B$. See [Top blocks, section 3](TopBlocks.md) and [checks](top_blocks.py).

### Limits of the optimization

[Minimum-edge selection](MinimumTop.md) forces any competing top to replace its lost edges. Edges among outsiders and compulsory contacts may pay that entire requirement. Savings attributable to optional incidences are already bounded by optimizing each row directly for total multiplicity. The [eight-vertex regression](RegressionGuide.md#eight-vertex-counterexample-to-sparsest-top-selection) additionally shows that the sparsest top can be strictly worse for the exact survivor objective, with an unbounded gap after optimal allocation across copies. Top-selection heuristics are paused.

## Other smaller-cap tools

| Input | Reusable statement | Source |
|---|---|---|
| A partition crossed by a mark $e$ | Fix one safe $(C+1)$-set of $G-e$. All its original triangles contain $e$. Its restrictions are ambient safe in the pieces, with total deficit $\sum_i a_i-C-1$ for ambient ranks $a_i$. Reuse this same witness for every cut crossed by $e$. | [Crossing erasures, sections 1 and 6](CrossingErasures.md) |
| A separator $Z$ and pieces $V_i$ with no forbidden set meeting two pieces | For one safe boundary choice $B$, let $a_i$ be the ambient piece ranks and $l_i(B)$ the losses from requiring compatibility with $B$. Then $\sum_i l_i(B)\ge \lvert B\rvert-(C-\sum_i a_i)$. Use this same table for deletions and pivot failures. The graph-separator argument excludes cuts of size at most three. | [Arbitrary openings](ArbitraryOpenings.md) and [coupled separators, sections 3–5](CoupledSeparators.md) |
| A fixed safe exterior $R$ of size $C-d>0$ and disjoint candidates | Remove individually blocked candidates. A subgraph on the rest certifies all its intrinsic safe sets as returns if original bare pairs and pairs with tips in $R$ remain bare, and every original internal triangle survives or contains a bare edge. Order above $M(d)$ then contradicts the cap. | [Inductive returns, section 1](InductiveReturns.md) |
| A retained vertex $r$ with $b_r$ bare neighbours and marked-neighbour link $L_r$ | A certificate isolating $r$ after removing its bare neighbours needs at least $\Delta_1(C)-b_r$ further omissions. Covering the link gives $\deg(r)\ge\Delta_1(C)+\alpha(L_r)$. | [Tip release, section 3](TipRelease.md) |

For a cut crossed by marks whose two **intrinsic** ranks sum to $C+1$ and are both below $C$, the smaller side is triangle-free and equal ranks are impossible. If the ambient sum is also $C+1$, every edge of the smaller side is bare in $G$. See [Kernel descent, section 3](KernelDescent.md). Only the last conclusion uses the extra ambient equality.

## Changing contacts

Opening a marked vertex $v$ means removing all its old contacts. A new independent neighbourhood in $G-v$ creates only bare edges. It suffices for that neighbourhood to meet every intrinsic safe $C$-set of $G-v$, since an excess must use $v$. [Distance two](DistanceTwo.md) treats the fully sharp setting. Sharpness means that each triangle is the only triangle in some bare-edge-free $(C+1)$-set. It must be justified wherever used.

For multiple sites, [return slots](ReturnSlots.md) allows a triangle-free site graph with independent contact rows disjoint across site edges. For an independent pivot pool, individually available pivots can all return together. [Pooled returns](PooledReturns.md) therefore counts their total contribution against missing labels without a permanent grouping. No choice of pool is guaranteed.

### A common budget for both outcomes

Open $P$ of size $p$ touching a mark and set $H=G-P$. For $1\le b\le C$ and $0\le k\le b$, let $z_k$ be the least additional deletion size allowing one assignment of $k$ labels to an independent union in the surviving exterior, at most one label per point. Every surviving safe $T$ must represent at least $|T|-(C-b)$ distinct labels when this is positive. The assignment may depend on the deletion.

[Coupled traces, section 2](CoupledTraces.md) gives the sufficient inequality
$$
 z_k\le \Delta_{b-k}(C)+M(k)-k-p .
$$
The auxiliary triangle-free graph adds $M(k)-k$ sites at output cap $C-b+k$. Thus $k=0$ tests deletion and $k=b$ tests equal-cap recovery. To compute survival, record every choice of one actual supporting tip per internal edge of $T$ in $H$. Some record must survive for $T$ to survive. A deletion can cross the proposed boundary. A packing lower bound on $z_k$ alone cannot prove this inequality.

## Where the signing line ended

[Rank three](RankThree.md) shows that varying the erased support and legally restoring edges recovers exactly [simultaneous erasure](SimultaneousOwnership.md). At order $M(C)+1$ any successful output must retain triangles admitting **no** edge two-colouring splitting every triangle. Otherwise its bare edges together with one colour form a triangle-free spanning graph whose independent sets are safe in the output. Ramsey order supplies a contradiction. Singleton constraints must be removed before using the common outside-witness list.

The missing step is to produce an affordable construction somewhere in the same first failure. No existence argument is known here for a surviving Ramsey subgraph. Further signing encodings, the numerical windows and the local contact budgets are paused. A future approach can be judged by whether it actually supplies a smaller-cap reduction or changes contacts at the original order.
