# Ramsey recovery with extra groups

How much is lost if one needs $u+s$ groups to get $u$ distinct hits on every maximum? It is possible to keep **the full order of magnitude of Ramsey recovery for $s=O(\log u)$**. Uniformly for integers $u\ge1,s\ge0$ the optimal universal number of new sites is
$$
                  \Theta\left(u+\frac{u^2}{s+\log(2u)}\right).                \tag{1}
$$
The upper bound is attained in order of magnitude by constraints of actual maxima in a single graph. The universal guarantee concerns bare sites contacting the designated groups. It uses every deficit level. It extends the exact-group construction of [PinRelease §2](PinRelease.md) and interpolates between Ramsey anchors and the linear regime of [CodedVeto](CodedVeto.md).

## 1. Finite rule and its exact scope

Take a four-clique-free host $H$ with safe rank at most $c$. Safety excludes triangles and edges without a tip, in the indicated graph. Let $P_1,\ldots,P_{u+s}$ be disjoint groups with independent union $R$ in $H$. They may be empty. For each safe $T$ put $d(T)=c-|T|$. Assume
$$
            |\{i:P_i\cap T\ne\varnothing\}|\ \ge\ u-d(T).                 \tag{2}
$$
This permits $s+d(T)$ misses. Inclusion-maximal $T$ suffice because removing a point loses at most one hit.

On $n=u+s$ positions define $F(u,s)$ as the maximum order of a triangle-free site graph $Q$ with sets $A_v\subseteq[n]$ disjoint across edges of $Q$ and
$$
                \left|\bigcup_{v\in J} A_v\right|\ge s+|J|                 \tag{3}
$$
for every **nonempty** independent $J$ of $Q$. Attach each site to every point in its indicated groups. All new edges are bare by independence of $R$ and disjointness across template edges. Old supports remain fixed. A selection of sites $J$ over $T$ can use only missed groups, so (2) and (3) pay $|J|\le d(T)$. We gain $F(u,s)$ points at cap $c$. Necessity for the universal test, even with arbitrary contacts into the union, is proved in §4.

**Use at first failure.** Let $G$ be of maximum order $N=L(C)>M(C)$ at the least failing cap, then minimum marks, with $M(b)$ triangle-free Ramsey order at independence bound $b$. Suppose $H$ has order $N-p$, at least one fewer mark and $c\le C$. This includes induced openings touching a mark and intermediate installations on the retained roots of PinRelease. Then (2) forces
$$
 \begin{cases}
     F(u,s)<p & (c=C),\\
     F(u,s)\le p-(N-M(c)) & (c<C).
 \end{cases}                                                            \tag{4}
$$
At equal order and cap the mark improvement is strict. For a smaller cap the second assertion only uses order.

More explicitly, in PinRelease keep the actual retained rows and template on $t$ roots, releasing the other $p$. For every live exterior selection $S$ let $a(S)$ be the maximum number of retained sites selectable together with $S$ in that installation. For groups in the exterior the exact condition (2) is
$$
             \#\text{groups hit by }S\ \ge\ u-c+|S|+a(S).
$$
Indeed a choice attaining $a(S)$ has the smallest deficit over that exterior part. The earlier bound $|O(S)|+\min(h,|X(S)|)$ can replace $a(S)$ when upper-bounding it by the table on all gaining traces. If the bill in (4) fails, some actual selection with $d(T)<u$ misses at least $s+d(T)+1$ groups. In particular the new groups and old guards cannot be tested against independently chosen favourable selections.

## 2. Paying the surplus once across all repetitions

Let $B$ be any triangle-free graph with maximum independent set $I$ of size $b\ge1$. Write $D=B-I$. Suppose each vertex of $D$ can be given $s$ colours out of $z$, disjoint on adjacent vertices. For example $z=s\chi(D)$ suffices. For any positive integer $l$,
$$
            lb+z\le u+s \quad\Longrightarrow\quad
            F(u,s)\ \ge\ l|D| .                                         \tag{5}
$$
Use $l$ disjoint copies of $D$ with separate banks of $b$ positions indexed by $I$. A vertex requests the positions of its neighbours in $I$ in its own bank. Additionally it requests its $s$ colours in a **single shared palette** of $z$ further positions. Adjacent vertices share neither an anchor by triangle-freeness nor a colour by construction. Within any copy an independent set of $j$ sites requests at least $j$ anchors, since all unrequested anchors could join it in $B$. Summing over copies gives $|J|$ distinct bank positions. As soon as any site is used there are also at least $s$ palette positions. This proves (3).

The palette can reuse its entire budget across arbitrarily many copies. This builds on the colour component in [HubForests](HubForests.md), here allowing any surplus with a matching asymptotic upper bound. For $s=0$ the exact value is $M(u)-u$ by taking $B$ extremal and by adjoining all positions to any feasible code as independent vertices. Every nonempty selection of sites then leaves at most $u-|J|$ positions available.

## 3. Uniform asymptotics

For every $s$, (3) gives $\alpha(Q)\le u$. Adjoin any $u$ of the $u+s$ positions as independent vertices with the indicated contacts. Each nonempty independent $J$ still sees at least $|J|$ positions after dropping the other $s$, so the enlarged triangle-free graph has independence at most $u$. Each site needs at least $s+1$ positions, while each position can serve at most $u$ sites since its users are independent. Thus
$$
               u\le F(u,s)\le \min\{M(u)-u,u(u+s)/(s+1)\}.                \tag{6}
$$
The lower bound uses $u$ isolated sites requesting every position. If $s\ge u-1$ two rows cannot be disjoint, so this lower bound is exact.

We use [classical Ramsey growth](RankLoss.md), $M(b)=\Theta(b^2/\log(2b))$, and the triangle-free chromatic bound proved in [ColourMatchings §3](ColourMatchings.md#3-a-packing-bound-without-a-growth-hypothesis). An extremizer $B$ has independence exactly $b$ and for absolute constants $K,k>0$ satisfies
$$
           \chi(D)\le K b/\log(2b),\qquad |D|\ge k b^2/\log(2b).
$$
The first follows from the order bound and $\chi(B)=O(\sqrt{|B|/\log(2|B|)})$. The second absorbs bounded $b$ using $M(b)\ge2b$.

Put $x=u/(s+\log(2u))$. For bounded $x$ the $u$ isolated sites suffice up to a constant. For large $x$ choose
$$
 b=\lfloor\epsilon x\log(2x)\rfloor,\qquad l=\lfloor u/(2b)\rfloor
$$
with a sufficiently small absolute $\epsilon>0$. For large $u$, $x\le u$ and $b\le\epsilon u$. For sufficiently large $x$ we have $\log(2b)\ge\frac12\log(2x)$, so $s\chi(D)\le 2K\epsilon sx\le u/2$. Thus (5) applies and gives $\Omega(ub/\log(2b))=\Omega(ux)$. Together with (6) this proves (1) with absolute constants. No regularity of individual Ramsey jumps is used.

## 4. A sharp host with actual witnesses

Use $g\ge M(u)$ disjoint blocks of $n=u+s$ independent labels, all labels together independent. Put $m=gn$. The options are all $u$-subsets of individual blocks, counted with block identity. Write $f=g\binom nu$. Use the [binary switch host](CodedVeto.md#4-realizing-the-gap-on-one-graph) with $m$ levels. In each level take a full binary tree with the options as leaves. Each internal node supplies a fresh edge with its two endpoints seeing the option vertices in the respective child subtrees. Each option vertex sees exactly the labels outside its subset in addition to its switch contacts. There are no other edges. This is triangle-free.

Put $D_0=m(f-1)$. With no selected options a level contributes at most $f-1$. With $j>0$ selected options, exactly $j-1$ switches have both endpoints forbidden, the branching nodes of the pruned tree. Hence that level contributes at most $f$, attained for any single compatible option. With options present all selected labels fit in one option. The cap is $c=D_0+m+u$, attained with any prescribed option repeated across levels and its $u$ labels. Without labels the rank is exactly $c-u$.

Identify positions across blocks by any fixed numbering within each block. With options present, every selection of deficit $d<u$ contains at least $u-d$ labels in a single block. Without options its size is at most $D_0+m$. Thus (2) holds.

Conversely install any triangle-free graph of sites with arbitrary bare contacts only to the labels, retaining the host. For an independent nonempty $J$ of sites let $Z$ be the union of their contacts in **one** block. If $|Z|<s+|J|$, choose a $u$-subset of this block meeting $Z$ in $\max(0,|Z|-s)$ points. Use its maximum and drop exactly those points. All sites of $J$ can now join, exceeding $c$. Therefore the rows restricted to this one block satisfy (3), including disjointness across site edges by bareness. The exact optimum on the host is $F(u,s)$.

For comparison the largest number of **ordinary full-credit groups** on the same labels, each missed group costing one deficit with no extra allowance, is exactly
$$
                        b_*=\left\lfloor\frac{u+s}{s+1}\right\rfloor .
$$
Every group must hit every maximum option and hence use at least $s+1$ points per block. Conversely use disjoint sets of $s+1$ per group in each block. Missing $j\ge1$ groups at deficit below $u$ omits at least $j(s+1)$ points of the occupied block, costing at least $j(s+1)-s\ge j$. At larger deficit use $b_*\le u$.

For example $s=\lceil\log(2u)\rceil$ still permits $\Theta(M(u))$ sites while the ordinary single Ramsey template at $b_*$ gives only $O(u^2/\log^3 u)$ sites. Even adding $u$ full-row copies to that count leaves the same asymptotic separation. At $s$ proportional to $u$, $b_*$ is bounded while (1) gives linear recovery, also available then from full-row copies. The logarithmic regime gives a separation from both individually.

Deleting any subset $Y$ of labels and using disjoint Ramsey recovery together with isolated sites seeing surviving labels cannot exceed $u$ net sites. The rank drop $d$ is at most $u$ and at most $|Y|/g$ by a least-hit block. A disjoint part of independence $e\le d$ has at most $M(e)\le |Y|$ points (use $M(0)=0$ and $g\ge M(u)$). A selection of size $c-u$ avoiding the labels permits all isolated sites and $e$ more vertices. This comparison is restricted to the stated opening. The host is below extremality.

## 5. Choosing the groups rather than assuming them

Fix any independent $R$ in the host of §1. Record each distinct $A=T\cap R$ from selections of deficit below $u$ with its least such deficit $d_A$. If
$$
      \sum_A\binom{n}{s+d_A+1}
                 \left(1-\frac{s+d_A+1}{n}\right)^{|A|}<1,                \tag{7}
$$
then (2) can be supplied. Use $0^0=1$. Colour points of $R$ independently uniformly with $n$ colours. Failure for a trace requires missing a specified set of $s+d_A+1$ colours for some such set. The union bound proves (7). When the numerical bound (4) on $F(u,s)$ would be violated this forces the opposite inequality on **every** independent reservoir.

There is also a deterministic obstruction when (7) overcounts. Suppose avoiding $R$ costs at least $u$ ranks, so each $A$ has at least $u-d_A$ points by removing $A$. From each $A$ choose any $u-d_A$ points and make them a clique in a graph on $R$. If this graph is $n$-colourable, (2) follows. Therefore when (4) would be violated, **every** such choice has a nonempty induced subgraph of minimum degree at least $n$, by greedy removal. In particular, with $r_A=u-d_A$,
$$
                         \sum_A\binom{r_A}2\ \ge\ \binom{n+1}2 .
$$
The degrees here measure co-occurrence on actual traces. No edges in this auxiliary graph are assumed to be original contacts.

## 6. Spend the surplus before colouring

The obstruction in §5 must survive **physical deletions**. Fix any nonnegative integer $f_0\le F(u,s)$, for example from (5), and put
$$
      B=\begin{cases}
         f_0-p & (c=C),\\
         f_0-p+N-M(c)-1 &(c<C).
        \end{cases}
$$
Assume $B\ge0$. For every $Y\subseteq R$ of size at most $B$, keep only the original traces $A$ disjoint from $Y$. No colouring with $n$ colours can meet the quotas $r_A$ on this remaining list. Indeed delete $Y$ in the host. Every intrinsically safe selection left was safe before deletion and has exactly its old intersection with $R$ because it avoids $Y$. The old minimum deficits give the stronger quotas. A colouring would install $f_0$ sites and win by the order calculation even after this expenditure. The original mark loss persists. In particular (7) must still fail on this restricted list.

Assume again that avoidance costs at least $u$. Fix the choices of $r_A$ points once for all traces, with auxiliary graph $D$ as in §5. Any deletion making $D$ $n$-colourable costs at least $B+1$. In fact it suffices to remove whole cliques for traces meeting the deletion, even when their chosen points avoid it. Thus for the actual degrees $d_x$ in $D$ we have
$$
   B+1\le\sum_{x\in R}\left(1-\frac n{d_x+1}\right)_+,
   \qquad
   \boxed{\quad \sum_A\binom{r_A}2\ \ge\ |E(D)|\ \ge\ (2n-1)(B+1).\quad}     \tag{8}
$$
Indeed retain the points having fewer than $n$ earlier neighbours in a uniform random order. They admit greedy $n$-colouring. The expected deletion is the displayed sum. For every integral $d\ge n$,
$$
             (4n-2)(d+1-n)\le d(d+1)
$$
since the difference is $(d-2n+2)(d-2n+1)\ge0$. Summing proves (8). There are also at least $B+n+1$ points of degree at least $n$. Otherwise remove all but at most $n$ of these points using at most $B$ deletions, colour those left among them first, then greedily colour all points of degree below $n$. Each high-degree point requires repeated appearances since a single chosen clique supplies at most $u-1$ neighbours.

For example, for $s=O(\log u)$, $u$ growing, $c=C$ and $p=o(M(u))$, a row of avoidance loss at least $u$ forces $\Omega(u^3/\log u)$ distinct pairs co-occurring in shallow traces **under every choice of their quota subsets**. This conclusion uses only the finite construction, Ramsey growth and extremality. Distinct pairs need not come from distinct selections.

The construction provides groups under these criteria and determines their universal recovery scale. It does not establish a suitable independent reservoir or rule out the simultaneous trace obstruction at a least failure.

[Checks](surplus_groups.py) test the repeated template, a physical switch host, the loss profile and the ordinary-group comparison.
