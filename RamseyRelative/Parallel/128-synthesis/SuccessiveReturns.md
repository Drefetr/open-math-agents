# Smaller-cap reduction by successive returns

**Result.** Fix a total rank drop, pay any common preliminary deletion, and sort the remaining vertices by the local cost of returning one point. A low enough average on just the cheapest eligible pool pays for the whole drop. Variation in prices and common deletions that make later returns cheaper improve the bound. At equality the pool has constant price, its original bare edges form a matching, and every active link neighbour inside the pool is compulsory in every minimum link cover. The whole vertex set cannot attain equality at the initial state for a drop of at least two.

This is a sufficient smaller-cap reduction and a necessary obstruction at all depths. I do not prove that some depth pays. The proof uses no edge changes and no comparison between consecutive Ramsey jumps.

## 1. Returns with frozen conflicts

Use [the first-failure setting](StructuralGuide.md). Write $n=M(C)+1$, $\Delta_d(C)=M(C)-M(C-d)$ and $1\le d<C$. Assume the smaller-cap comparison. Only the order and safe cap of this one graph $G$ are needed, so the result applies in particular to a minimum-marked first failure.

Pay for any seed deletion $Y$, with $y=|Y|\le\Delta_d(C)$. In the remaining set $W$ use only the **original** forbidden sets contained in $W$. These are the original bare pairs and original triangles. Write $s(W)$ for this ambient rank. For $v\in W$ let $B_W(v)$ be its remaining original bare neighbours. Let $L_W(v)$ have as edges the pairs $uw$ with $vuw$ an original triangle still in $W$. Define
$$
 q_W(v)=1+|B_W(v)|+\tau(L_W(v)),
$$
where $\tau$ denotes minimum vertex cover size. This price cannot increase as $W$ shrinks. At the initial full vertex set it is $1+\deg(v)-\alpha(L_v)$ with $L_v$ the graph on the marked neighbours. After deletion newly bare pairs are **not** added to the price.

Choose any minimum link cover $K$ and remove the block
$$
 D=\{v\}\cup B_W(v)\cup K .
$$
The three sets are disjoint and $|D|=q_W(v)$. Every ambient safe subset of $W-D$ can take back $v$, since all original conflicts through it in $W$ were hit. This is the cheapest such block containing $v$ and hitting those conflicts outside $v$. Repeating and returning pivots in reverse gives
$$
 s(W_{\rm final})\le C-d.
$$
Intrinsic safety in the final induced graph implies ambient safety. Hence a total bill at most $\Delta_d(C)$ including the seed contradicts smaller-cap comparison. No intermediate bill has to pay for its own drop.

## 2. The cheapest pool theorem

Put $B=\Delta_d(C)+1-y$. Choose **any** pool $P\subseteq V(G)-Y$ of size $N\ge B$. Write $\mu$ for the mean of $q_{V-Y}$ on $P$. Then every first failure satisfies
$$
                         d\mu\ge B.                                  \tag{1}
$$
In particular it suffices to test the $B$ cheapest vertices for this bound. If $B<d$ the bound is automatic. For $Y=\varnothing$ and $d=1$ the smallest individual price is already at least $\Delta_1(C)+1$ by a single return. Larger drops need not have this same average price.

**Algorithm and exact accounting.** Keep the surviving part of $P$ as the pool. At each stage write $k$ for the number of returns still needed, $b$ for the unpaid part of $B$, $N$ for the current pool size and $\mu$ for its current mean. Initially $k=d,b=B$. While $k>0$ and $b>0$, we have $N\ge b$ because each block removes at most its price from the pool. Take a cheapest remaining pool vertex of price $q$ and any minimum block $D$ as above. If $q\ge b$, stop since this step alone reaches the unpaid bill. For $k\ge2$ and $q<b$, stop before taking the step only if $k|D\cap P|>N$ and $\mu>q$. Otherwise perform it. Update $k$ by subtracting one and $b$ by subtracting $q$. At $k=1$ the price comparison alone decides the step.

For a performed step with $k\ge2$, set $m=|D\cap P|$ and
$$
 L=\sum_{u\in D\cap P}(q_W(u)-q)
   +\sum_{u\in P-D}(q_W(u)-q_{W-D}(u)).
$$
Both terms are nonnegative. As $m\le q<b\le N$, the next pool is nonempty. Its mean $\mu'$ obeys $(N-m)\mu'=N\mu-mq-L$. Consequently
$$
 k\mu=q+(k-1)\mu'+g,\qquad
 g=\frac{(N-km)(\mu-q)+(k-1)L}{N-m}\ge0.                            \tag{2}
$$
For $k=1$ use $g=\mu-q$ and terminal potential zero. At either early stop the remaining potential $k\mu$ is at least $b$, since $m\le q\le\mu$. Otherwise completing all returns for less than $B$ gives the contradiction of section 1. Telescoping thus proves, with initial mean $\mu_0$,
$$
                     d\mu_0\ge B+\sum_{\rm steps}g .                 \tag{3}
$$
In particular if an accumulated gain ever exceeds $d\mu_0-B$, the remaining potential is below the remaining bill. The algorithm must finish affordably. The calculation is valid on every branch of the ties. After a performed step with $k\ge2$, one can even replace the surviving pool by the cheapest $b-q$ vertices of the whole remainder, using the pre-step value of $b$. This lowers the next mean weakly, since $N-m\ge b-q$. Add $(k-1)$ times that decrease to $g$ and use the new pool thereafter. Using exact covers is a mathematical choice, with no polynomial running-time claim.

## 3. A structural obstruction on the low-price vertices

For $d\ge2$ and $d\mu_0=B$ the first step must have $g=0$ for **every** cheapest choice and minimum cover. If $q<\mu_0$, then $dm\le dq<d\mu_0\le N$, giving a positive gain. Thus the prices are constant and every pool vertex may start. No surviving pool price can drop.

Two elementary sources of a drop give concrete restrictions.

* If $u,v,w$ are distinct pool vertices with $uv,vw$ originally bare, pivot at $u$. The vertex $w$ cannot be adjacent to $u$, so it survives and loses the bare neighbour $v$. Hence original bare edges within the pool form a matching.
* Suppose $w$ in the pool is a nonisolated vertex of the current link of $v$ in the pool's ambient remainder $W$, with $v\in P$. If some minimum cover at $v$ omits $w$, choose it. For a link edge $wu$, both $v,u$ are removed. The link at $w$ loses the edge $vu$ with **both** ends removed. Its cover number drops by at least one, since any old minimum cover spends at least one point on that edge and restricts to a cover afterwards. Thus every such $w$ belongs to every minimum cover at $v$.

In particular for the full initial pool any marked pivot has a nonempty link, and a minimum cover leaves some nonisolated vertex out. This forces strict inequality in (1) at $d\ge2$. For a smaller pool at equality, every active link at a pool pivot must have an outside nonisolated vertex. This still allows link edges inside the pool.

Quantitatively the second sum in $L$ is at least
$$
 \sum_{w\in P-D}\left(|B_W(w)\cap D|+\tau(L_W(w)[D])\right).
$$
Indeed restrictions of an old cover to the two sides pay both internal covers. This bound counts reductions in distinct future prices. Formula (2) converts them to savings without crediting a shared deletion twice. At equality the same reasoning repeats along any branch while at least two returns remain, since the unpaid bill and potential remain equal.

### Outside vertices at equality

Suppose the **cheapest $B$** have equality for $d\ge2$, with common price $q=B/d$. Write $X$ for all current vertices of price $q$ and $W_0=V-Y$. Choose any sequence of $j<d$ pivots from the surviving members of $X$, with arbitrary minimum covers at each step. Let $U$ be the union of their blocks. Then $|U|=jq$, and every surviving vertex $w$, including those originally outside $X$, satisfies
$$
 |B_{W_0}(w)\cap U|+\tau(L_{W_0}(w)[U])
 \ \le\ q_{W_0}(w)-q_{W_0-U}(w)
 \ \le\ q_{W_0}(w)-q .                                                \tag{4}
$$

Indeed start the equality argument with the entire pool $X$. At least $(d-j)q$ members survive, still of price $q$. A cheaper outsider would give a pool of that size with mean strictly below $q$ by substituting it for one member. Section 2 applied to the remaining $d-j$ returns and unpaid bill $(d-j)q$ would finish the original reduction. The first inequality restricts a minimum cover on the initial link to $U$ and its complement. This uses the **union** of the blocks and can charge link edges whose ends disappeared in different steps.

More generally after any valid prefix of $j<d$ returns and total spending $s$ including the seed, with $s<\Delta_d(C)+1$, the cheapest $\Delta_d(C)+1-s$ surviving prices have sum at least
$$
 \frac{(\Delta_d(C)+1-s)^2}{d-j}.
$$
The proof restarts the algorithm with this unpaid bill. It uses the original target $C-d$ and the actual residue of the prefix, without identifying that residue with a smaller Ramsey extremizer.

## 4. What is gained and where the proof stops

In the complete tripartite graph with three classes of size $m\ge2$ the safe cap is $2m$ and every initial price is $m+1$. A first pivot removes itself and one whole other class. No original conflict remains on the survivors, so every subsequent price is one. For $2\le d\le 2m$ the actual bill is $m+d$, saving $(d-1)m$ over charging the unchanged mean. At $d=2$ the gain in (2) is already $m$. Recomputing bare status would charge extra for the remaining bipartite edges. The example checks the accounting only. Its order $3m$ is below $M(2m)+1$ even by disjoint edges.

The remaining obstruction can be tested at each $d$ and seed by sorting the actual prices, taking the cheapest $B$ points, and comparing their total with $B^2/d$. Any excess over that threshold must still cover the gains in (3) after multiplying the excess by $d/B$. Ties at the threshold force the matching and compulsory-cover conditions above. A graph with high prices throughout, or losses concentrated outside the cheap pool, is not excluded by the argument. The argument gives a lower bound on the cheapest prices. It supplies no conflicting upper bound in general. Resistance to this return strategy does not certify resistance to all smaller-cap deletions.

[Finite checks](successive_returns.py) test the identities and compatibility implications. This is a paper result with no new threshold or Lean claim.
