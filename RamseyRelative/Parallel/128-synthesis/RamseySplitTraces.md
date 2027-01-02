# The number of traces needed to resist triangle-free contacts

A binary split in [ExchangeCircuits](ExchangeCircuits.md) can be replaced by a random map to a triangle-free graph. For traces with $t$ mutually eligible labels the sharp leading term of the logarithm of the number needed for resistance is **$t\log t$**. The upper example uses actual maxima. A related family admits an order gain on a fixed opening where all binary splits fail.

We also apply the bound **after removing a vertex of maximum marked degree**. There it applies separately to the maxima through each remaining vertex, even when no eligible old pair existed before deletion.

## 1. Which witnesses must survive?

A graph is four-clique-free and safety forbids triangles and bare edges (edges in no triangle). Use $L(C)$ for maximum order at safe cap $C$ and $M(a)$ for maximum triangle-free order at independence at most $a$. In a least failure $L(C)>M(C)$. Take an independent set $P$ in a host $H$. On $P$ form $D$ by joining labels with disjoint open neighbourhoods in $H$. Any triangle-free subgraph $F\subseteq D$ can be added with all edges bare. A new triangle would use one new edge with a common old neighbour, or three new edges, since $P$ was independent. No old support changes.

Here are two uses. In each, for **every** such $F$ a member of a fixed witness family must have trace on $P$ independent in $F$.

1. **Order gain.** In a graph $G$ of order $L(C)$, add a new point $z$ on an originally safe row outside $P$, as in [ExchangeCircuits §4](ExchangeCircuits.md). Use $H=G+z$. Witnesses are the original maxima that can accompany $z$. Indeed the row creates no four-clique and supports no old bare edge. Every excess after installing $F$ must use $z$ and a compatible original maximum. If no trace survives, the installation gains a vertex at cap $C$. One may additionally test contacts to $z$ itself by including it among the independent labels and including it in every witness.
2. **Prescribed vertex after deletion.** Minimize marks (edges in triangles) at order $L(C)$ and take a vertex $v$ of largest positive marked degree $g$. Now $H=G-v$. Fix **any** $x\in H$. Witnesses are all intrinsic safe $C$-sets in $H$ containing $x$. To see this, let $K=H+F$. Deletion lost at least $g$ marks, and $K$ has maximum marked degree at most $g$. Install a copy of $x$ on its neighbourhood in $K$, omitting one marked neighbour if any. It costs at most $g-1$ marks since internal row edges already have tip $x$. By minimality an excess must use this copy with a safe $C$-set in $K$. If $x$ is missing, remove the omitted neighbour if selected and insert $x$. All bare neighbours were excluded and every blocking pair still present would have blocked the copy. This gives a maximum through $x$, as in [MarkedRequests](MarkedRequests.md). It was safe in $H$ and avoids $F$. Thus killing all these traces for **one** $x$ pays for strict mark descent.

The second test can use pairs whose only old common neighbour was $v$. This matters because maximizing bare edges after minimizing marks would otherwise leave no eligible pair in $G$. The conclusions concern separate witnesses for separate prescriptions of $x$.

## 2. A finite price including overlapping groups

For each witness record only the edge set of $D$ induced by its trace. Keep distinct inclusion-minimal records $E$. If a smaller record is hit so is every larger one. An empty record defeats this method.

Fix one triangle-free palette graph $J$ on $m$ colours. Colour each label independently uniformly and install those edges of $D$ whose colours are adjacent in $J$. This is triangle-free. Let $p_J(s)$ be the chance that $s$ independent draws with replacement have independent image in $J$. For every record choose cliques $A$ of its edge graph of size at least two with nonnegative weights $\lambda_{EA}$ satisfying $\sum_{A\ni i}\lambda_{EA}\le1$ at each label, separately per record. Then
$$
 \boxed{\displaystyle 1\le\sum_E\prod_A p_J(|A|)^{\lambda_{EA}}.} \tag{1}
$$

Indeed survival requires each clique to have independent image. The probability of their conjunction is at most the indicated product. For completeness write each event indicator as its own power $\lambda$ for positive weights. Integrate one coordinate at a time, applying Hölder with exponents $1/\lambda$ to the factors using that coordinate and filling unused weight with the constant one. Each such factor becomes its conditional integral raised to the same weight. Iteration proves the claim. Now take a union bound. The palette is common, though the clique packings can depend on the record. Strict failure of (1) gives a successful installation in the respective construction.

## 3. The sharp leading term

Suppose every record contains a clique of size $t\ge2$. Choose $m=M(a)$ and a witnessing graph $J$ for any integer $a\ge1$. Each independent image fits inside an $a$-subset, so the number $b$ of minimal records satisfies
$$
 b\ \ge\ \frac{(m/a)^t}{\binom ma}
 \ \ge\ (m/a)^{t-a}\exp(-a). \tag{2}
$$
With $a=\lfloor t/\log t\rfloor$, the [triangle-free process lower bound](https://arxiv.org/abs/1302.6279) $M(a)=\Omega(a^2/\log a)$ gives
$$
 \log b\ge t\log t-2t\log\log t-O(t).
$$
There is a simultaneous gain for the deletion test. If the clique hypothesis holds on the trace of every intrinsic maximum of $H$, their number is at least
$$
 \frac{|H|}{C}\frac{(m/a)^t}{\binom ma}.
$$
Indeed after **each single installation** the surviving maxima cover all of $H$ by the prescribed-vertex argument, so at least $|H|/C$ survive. Take expectations over the common palette. This counts actual maxima, since identical traces may cover different vertices. At first failure $|H|\ge M(C)$.

This applies even if different witnesses obtain their $t$ labels in different regions. Conversely on $p=M(t-1)+1$ mutually eligible labels all $t$-subsets suffice, since every triangle-free installation has an independent $t$-set. Here $p=O(t^2)$ already follows from the elementary Ramsey recursion, so $\log\binom pt\le t\log t+O(t)$. Thus the coefficient one is best possible. This sharpness concerns the trace problem, without extremal order.

## 4. Realization and separation on the same opening

For any $p\ge t\ge3$ realize all $t$-subsets as the minimal traces of actual maxima. Encode “at least $t$ of $p$ bits are true” by requiring a true bit in each $(p-t+1)$-subset. Split long clauses into clauses of length at most three with private auxiliary bits. Explicitly replace $a\lor b\lor R$ by $(a\lor b\lor y)\land(\neg y\lor R)$ for fresh $y$ while the length exceeds three. Existentially eliminating $y$ restores the clause. Variables within each clause are distinct. One can instead use polynomial size. Introduce a bit $b_{ij}$ for at least $j$ successes in the first $i$ places, set $b_{i0}$ true and $b_{0j}$ false for $j>0$, and require $b_{pt}$. For $1\le i\le p,1\le j\le t$ impose
$$
 b_{ij}\ \Longrightarrow\ b_{i-1,j}\lor (b_{i-1,j-1}\land x_i).
$$
Distribute the right side to obtain two clauses. By induction every asserted count is valid, and the true counts give an extension. Again original bits appear only positively.

Use a bare pair for each bit, one endpoint per truth value. Let $P$ consist of the original true endpoints. For a three-literal clause use a pentagon with three consecutive terminals. Each terminal sees the bit endpoint falsifying its literal. A maximum independent pair must contain a terminal, and each terminal can be the sole terminal of such a pair. For two literals use an edge with both ends terminals, and for one use one terminal alone. The graph is triangle-free by distinctness within clauses. Original variables occur positively only, so each original true endpoint still has only its mate as neighbour.

For each $i\in P$ add a private neighbour $y_i$ with two private leaves. The upper bound $C$ from one per bit pair, the independent capacities of the clause gadgets and two per leaf pair with centre is attained exactly by satisfying assignments extended by maximum compatible choices, always using both leaves. In particular the labels have disjoint neighbourhoods. Install $z$ on the independent row of all $y_i$. Every old maximum can accompany it. No crossing to $z$ is eligible because each label shares its $y_i$ with $z$. Thus the only remaining question is whether the installation on $P$ has an independent $t$-set.

* At $p=M(t-1)+1$ this realizes the upper example of Section 3.
* At $p=2t-1$ every binary split has a shore of size at least $t$, so every split fails. A pentagon and $t-3$ disjoint edges give a triangle-free installation on these very labels with independence $t-1$. The old rank drops, and installing $z$ gains one vertex at the original cap.

These controls lie below Ramsey order since every block has order at most $5/2$ times its capacity, with strict saving at each bit, and disjoint pentagons and at most one edge give $M(C)\ge\lfloor 5C/2\rfloor$. They do not show that an actual minimum-marked failure supplies large eligible cliques in its traces. In particular even one empty record prevents (1) from giving descent. [Checks](ramsey_split_traces.py) verify the local encoding, the same-opening separation and the overlapping probability bound.
