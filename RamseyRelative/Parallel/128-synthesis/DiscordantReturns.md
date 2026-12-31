# Simultaneous returns with different covers

[SharedReturns](SharedReturns.md) used one cover per owner. Here each proposed group chooses its own cover. The extra cost of combining them can be charged to a **forest of actual base edges**, each tipped by an owner whose two proposals disagree. At Ramsey order a positive fraction of eligible candidates forces a linear number of exterior conflicts or disagreements for bounded group size, in one safe selection. We allow triangles using two candidates.

## 1. A forest for the excess

Use the residual sets $A,T',X'$ of [UniformExchanges](UniformExchanges.md#1-the-simultaneous-inequality). Write $J_y=G[N(y)\cap A]$ and $\tau(U)$ for the cover number of the union of links of $U$. In particular
$$
 \tau(Y)\ge |Y|\quad(Y\subseteq T',\ |Y|\le h).
$$
A proposal $(Y_i,B_i)$ has $Y_i\subseteq T'$, $B_i\subseteq A$ covering all its links and $|B_i|=|Y_i|\le r\le h$. Put $W=\bigcup_iY_i$, $B=\bigcup_iB_i$. A disagreement at $y\in Y_i\cap Y_j$ is an edge $ab\in J_y$ with $a\in B_i-B_j$, $b\in B_j-B_i$. Thus $yab$ is an original triangle.

**Forest theorem.** In any order of the proposals there is a forest of at least
$$
                         |B|-|W|                                      \tag{1}
$$
disagreement edges. Each has one designated endpoint new at its step, all such endpoints distinct. At most $r^2$ edges have any one owner.

Indeed let $W^-,B^-$ denote the earlier unions. Put $R=Y_i\cap W^-$ and $D=B_i\cap B^-$. The increment of the excess is $|R|-|D|$. Both $B_i$ and $B^-$ cover the links of $R$. After deleting $D$ their remaining edges therefore run between $B_i-B^-$ and $B^--B_i$. Their cover number is at least $|R|-|D|$ by the short bound on $R$. By König take a matching of at least this size. For each edge choose a tipping owner in $R$ and any earlier proposal containing that owner. It must contain the old endpoint since it misses the new one. This witnesses the required disagreement. Each step attaches distinct new leaves to old vertices, proving (1) by summation.

Fix one proposal containing $y$. Its cover meets every disagreement edge at $y$. Each endpoint of such an edge is omitted by some cover of $J_y$ of size at most $r$, so has degree at most $r$ in $J_y$. Summing over the at most $r$ cover points proves the bound. In fact one can charge just the number of distinct disagreement edges at $y$.

## 2. Paying jointly for actual conflicts

Take any originally safe $Z\subseteq X'$. For each $x\in Z$ choose a list of proposals whose combined image covers $J_x$. Take the unions $W,B$ over all lists. For example if $x$ has at most $L$ neighbours on $A$ and every edge of $J_x$ has an endpoint occurring in some proposal image, at most $L$ proposals suffice. Different occurrences of an owner can make different choices even within one list.

Record every original bare pair or triangle in $W\cup Z$ meeting both sides. Let $\beta$ be the minimum number of owners hitting these records. The rest of $W$ can join $Z$ since each side was originally safe. The simultaneous inequality of UniformExchanges gives
$$
 |B|\ge(1-\lambda)(|W|-\beta)+(1-\mu)|Z|.
$$
Thus for the forest $F$ of Section 1
$$
 (1-\lambda)\beta+|F|\ \ge\ (1-\mu)|Z|-\lambda |W|.                 \tag{2}
$$
For $\mu=1/2$, $\lambda=1/(2h+2)$ and $h\ge 2rL$, the right side is at least $|Z|/4$ with the list bound above. Alternatively it is always at least $|Z|/2-C/(2h+2)$, with **no list bound**.

A disagreement record uses its owner, the one or two candidates providing the proposals, and a designated endpoint of the edge (either choice is allowed). Keep both endpoints in the witness. Take a maximal packing of exterior and disagreement records disjoint on owners, candidates and designated endpoints, avoiding $q$ specified owners. Write $m$ for its size. Then
$$
 \boxed{\quad |Z|/2-C/(2h+2)\ \le\
              (1+r^2)(q+2m)+2m .\quad}                            \tag{3}
$$
Indeed discard the at most $2m$ used candidates and their lists. In the remaining union all exterior records meet the vetoed or used owners, at most $q+2m$ in total. Rebuild the forest there. At most $r^2(q+2m)$ edges use those owners. Every other edge must have its new endpoint already designated by the packing, or it extends the packing. This costs at most $m$ more. Apply (2), allowing $m$ for the lost candidate weight. Under the short list assumptions one can replace the left side by $|Z|/4$ by the same proof.

The undesignated endpoint can recur. The forest itself need not have a large matching. The packing can use disagreements outside a particular forest because we rebuild after discarding candidates.

## 3. A Ramsey order consequence

Let $U$ be the points of $A$ in **no** proposal image of size at most $r$, allowing every cover. Let $E$ consist of the $x\in X'$ with no edge of $J_x$ inside $U$. For any $1\le b\le C$, if $|E|>M(b-1)$, smaller-cap comparison in $G[E]$ supplies an originally safe $Z$ of size $b$ (intrinsic safety implies original safety). Each candidate admits the lists above. Consequently (3) holds with $b$ in place of $|Z|$ on this one selection. Equivalently, if all such packings in safe selections have size at most $m$, then
$$
 |E|\le M\left(\left\lfloor C/(h+1)+2(1+r^2)(q+2m)+4m\right\rfloor\right)
$$
whenever the argument of $M$ is below $C$.

In the [stalled regime](UniformExchanges.md#2-all-short-exchanges-at-once) with $|X'|=\Omega(C^2/\log C)$ and $h\to\infty$, either $|U|\ge |X'|/C$ or $|E|>|X'|/2$ by counting the two incidences for each excluded candidate and using degree at most $C$. In the latter case Ramsey growth allows $b=\Omega(C)$, so with $q=0$ the packing has size $\Omega(C/(1+r^2))$. This uses no independence estimate for four-clique-free graphs. Eligibility now ranges over all covers simultaneously. The first alternative says every short group covering a point of $U$ must spend at least one more point than its order.

## 4. Why the disagreement term is necessary

Use a base path $u,a,b,v$, an owner $y$ adjacent to $a,b$, and a candidate $x$ adjacent to all four base points. Include no further edges. The graph is four-clique-free and every edge is supported. The base has maximum safe size four. With either exterior vertex present at least one base point must go, and with both present the path needs a cover of size two. There is no exterior conflict. The two proposals for $\{y\}$ using $\{a\}$ and $\{b\}$ together cover $J_x$. Neither alone suffices. The single disagreement edge $ab$ pays the entire excess. Disjoint copies give arbitrary excess with equality in (1) and in (2) at the unweighted cap price $\lambda=\mu=0$.

These controls are below Ramsey order. They explain why even local exact safety cannot turn every adaptive proposal into an exterior conflict. The remaining gap is to exclude many uncovered points or convert the packed records into a gain. In particular the designated endpoints do not give disjoint base pairs. [Checks](discordant_returns.py) exercise the forest construction, the packing and the controls. This is a paper proof.
