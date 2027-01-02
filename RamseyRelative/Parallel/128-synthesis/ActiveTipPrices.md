# Charging only simultaneously active tips

The return menu in [AdaptiveQuotas](AdaptiveQuotas.md) need not be supplied in advance. A triangle-free region has an exact return graph after the exterior is known. Using the [individual availability test](InductiveReturns.md), we turn its edge count into a **joint price on one safe exterior selection**. The price includes a logarithmic factor, is robust under further deletions, and counts a multiply supported edge only once. There is a finite test by weighted exterior rank. A family separates this adaptive construction from every fixed return of the same budget, even allowing the fixed return to change the deleted region.

## 1. A source of adaptive options

Use a four-clique-free graph $G$ of order $N$ and safe cap $C$. Freeze the original forbidden sets (bare edges and triangles). Fix a deletion $D$, with a triangle-free region $U\subseteq D$ of size $m$. No independence of $U$ is required. For a frozen-safe $T$ outside $D$ form
$$
 P_T=\{x\in U:T+x\text{ is safe}\},\qquad
 F_T=\{xy\in E(G[P_T]):xy\text{ is originally bare or has a tip in }T\}.
$$
A tip means a common neighbour. The maximum return from $U$ is exactly $\alpha(F_T)$, taking the vertex set to be $P_T$ including isolates. Indeed there is no internal triple, and forbidden sets with one or two returning points give exactly the two displayed tests. The entire graph $F_T$ is triangle-free. Thus no signing or edge changes are required.

If $\alpha(F_T)\ge k$ for every such $T$, we obtain a menu with possible returns $U$, payment $D$ and guarantee $k$. For a direct cap drop of $k$ it suffices to test **only intrinsically safe** $T$ in $G-D$ with $|T|\ge C-k+1$. If there is one, returning $k$ contradicts the original cap. This restricted test alone does not supply a menu for later compositions.

## 2. An edge price for all subregions in the same response

For an integer $d\ge1$ put
$$
 \Phi_d(h)=\max\left\{0,\ h-d,\ \frac{h(h-d)}{2d},\
                   \frac{h^2}{16d}\log_2\frac{h}{4d}\right\},
 \qquad \Phi_d(0)=0 .
$$
Every triangle-free graph of order $h$ and independence at most $d$ has at least $\Phi_d(h)$ edges. The first nontrivial term deletes one endpoint per edge. The quadratic term follows by selecting vertices earlier than their neighbours in a uniform order and applying Cauchy to $\sum_x1/(1+\deg x)$. For the logarithm let $e$ be the edge count. Retain at least half the vertices with degree at most $4e/h$. In their induced graph take a uniform independent set, with mean inclusion probability $p\le 2d/h$. For a uniform vertex expose the configuration outside its closed neighbourhood. If $z$ neighbours are available, the conditional inclusion probability is $1/(1+2^z)$ and the expected number of selected neighbours is at least $z/4$. Averaging yields $\mathbb E z\le 16ep/h$. Jensen gives $p\ge 2^{-1-16ep/h}$, hence the logarithmic term. No external independence estimate is used.

For $|T|=C-d$ the graph $F_T$ has independence at most $d$. Thus for every $X\subseteq U$ simultaneously, with $h=|P_T\cap X|$,
$$
 h\le M(d),\qquad
 |\{xy\in E(G[P_T\cap X]):N(x)\cap N(y)\cap T\ne\varnothing\}|
       \ \ge\ \Phi_d(h)-e_{\rm bare}(X).                             \tag{1}
$$
Here $M(d)$ is triangle-free Ramsey order at independence at most $d$, and the bare term counts original bare edges. At $d=0$ all points must be blocked individually. For safe $U$ the bare term vanishes. In particular, when $h/d\to\infty$ this forces $\Omega((h^2/d)\log(h/d))$ distinct supported edges in the safe case. All of their chosen tips must coexist in $T$, with repetition allowed.

## 3. A finite price for enforcing the obstruction

Fix a target drop $j\in[1,C]$ and $d=j-1$. For $a\ge0$ define the scalar
$$
 K(a)=\min_{0\le h\le\min(m,M(d))}
       \{a(m-h)+(\Phi_d(h)-e_{\rm bare}(U))_+\},                    \tag{2}
$$
over integers. At $d=0$ use just $h=0$ and $\Phi_0(0)=0$. Give an exterior selection $T$ the following score.

* Count $a$ for each distinct $x\in U$ blocked by a bare neighbour in $T$ or by a pair of $T$ completing a triangle with $x$.
* Count one for each distinct edge of $G[U]$ tipped by $T$ with both endpoints still unblocked.

If $\alpha(F_T)\le d$ the score is at least $K(a)$. This holds also for a small $T$ failing the requested return. Thus bounding the score strictly below $K(a)$ on all frozen-safe exteriors supplies the menu from §1. The minimum over $h$ lets the exterior trade one obstruction against the other.

Here is a linear upper test. On $V(G)-D$ give a point $y$ one unit per edge of $G[U]$ it tips and $a$ per original bare neighbour in $U$. For each triangle with one point of $U$ and two exterior points split another $a$ in any nonnegative proportions between those exterior points. Write $w_y$ for the total. The score is at most $w(T)$, as each counted event has a complete witness. Therefore an upper bound on the maximum safe weight suffices. For example a cover of $w$ by weights on subsets with known upper safe ranks costs the sum of each weight times the corresponding rank. One may use the original scores directly when a linear bound counts too many repeated tips.

**Ramsey test.** At a least failure suppose $N>M(C)$ and let $B=N-M(C-j)-|D|>0$. Take the hypergraph of exterior supports of score certificates of value at least $K(a)$. For each counted event take exactly one actual witness in the same frozen-safe exterior $T$ of size at least $C-j+1$. The support contains the exterior points of those witnesses only. Allow all such choices. One may instead use certificates consisting of any subcollection reaching the threshold. Then
$$
                        \tau(\text{supports})\ge B.                  \tag{3}
$$
Indeed, after any further exterior deletion $Y$ with $|Y|<B$, smaller-cap comparison gives an intrinsic survivor of size at least $C-j+1$ outside $D\cup Y$. It remains safe in $G$ and has return rank at most $d$. It supplies a certificate avoiding $Y$. Conversely a cheaper transversal gives a single induced graph of cap at most $C-j$ above its Ramsey price. If the threshold is zero the empty support makes the test vacuous.

The supports can be restricted to size at most $C$ and to selections satisfying (1) in every subregion with the actual deficit, including the zero-deficit rule. Thus when $K(a)>0$ there are at least $\lceil B/C\rceil$ pairwise disjoint nonempty supports by maximal packing. Their enclosing near-maxima need not be disjoint. The same argument applies to a linear test after deleting expensive exterior points. If $w$ is sorted in decreasing order then
$$
                   \sum_{i=B}^{B+C-1} w_i\ge K(a)                   \tag{4}
$$
with missing entries zero, by paying for the first $B-1$ points. Testing the maximum safe weight on the remaining vertices can be strictly stronger.

### A simultaneous application without a supplied region

Choose **any** original maximum as $U=D$. For $M(j)>C$ the budget $B$ is positive since $N-M(C-j)>M(j)$ by disjoint union. By successively deleting whole survivors, we obtain
$$
        1+\left\lceil (N-M(C-j)-C)/C\right\rceil
$$
pairwise disjoint original safe sets including $U$, all of size at least $C-j+1$. Before each draw the preceding sets cost strictly less than $N-M(C-j)$. The same conclusion works with a preliminary deletion away from $U$ subtracted from the numerator when it remains positive.

For **every ordered pair** $(A,T)$ of these sets and every $X\subseteq A$, at least one of the following occurs when $j\ge2$.

* At least half of $X$ has individual blockers in $T$.
* More than half of $X$ is individually available, and its induced edges with tips in $T$ number at least $\Phi_{j-1}(\lceil |X|/2\rceil)$.

Indeed (1) applies in both directions with no bare term, and the edge bound is nondecreasing in order and nonincreasing in positive deficit. No new exterior choice is made for the direction, the subset or the pair. In particular for $\sqrt{C\log C}\ll j\ll C$ there are $\Omega(j^2/(C\log C))$ such sets by [Ramsey growth](RankLoss.md). On a linear-sized subset the second alternative needs $\Omega((C^2/j)\log(C/j))$ distinct activated edges in that one comparison. An edge used in several different comparisons as an edge of the same $A$ must have different physical tips in the different target sets.

## 4. Discarding expensive blocks after seeing the exterior

There is a useful way to cap the cost of many active edges without losing the uniform return guarantee. Suppose $U$ is safe and partitioned into $U_i$. List the exterior points $Z_i$ that can individually participate in a blocking witness at a point of $U_i$, or tip an internal edge of $U$ incident to $U_i$. Use the same exterior for every block. If $T$ misses $Z_i$, the whole block can return together with all other missed blocks. Thus writing $\mathcal I(T)=\{i:T\cap Z_i\ne\varnothing\}$,
$$
           \alpha(F_T)\ge m-\sum_{i\in\mathcal I(T)}|U_i|.            \tag{5}
$$
One may discard any subcollection of the hit blocks and apply (1) to what remains, including the unhit blocks. In particular the same survivor used in (3) must pay (2) afresh on every remaining subregion, with its new order and bare count. This prevents many edges activated inside a few blocks from paying for the others.

For disjoint $Z_i$, a graph on their indices joining pairs that are completely joined by original bare edges gives a computable upper bound on the loss in (5), namely its maximum independent weight with weights $|U_i|$. This tests compatibility of the actual sources. At a least failure every affordable further deletion must still permit a single near-maximum exterior to hit blocks of weight at least $m-j+1$ when $m\ge j$. Deleting index classes at their distinct physical costs may therefore fund the reduction even without estimating any edge counts.

## 5. A separation against all fixed payments

Take two triangle-free graphs $F,H$ without isolates, of orders $n,q$, with independence numbers $s,t$ respectively. Build a region $U$ of $q$ disjoint copies of $F$, indexed by $H$. In copy $i$ give each edge its own $L>qn$ fresh tips adjacent to exactly its two ends in $U$. Call the set of tips of this copy $Z_i$. Join tip classes completely across edges of $H$, with no other edges.

All tip-to-tip edges are bare. Every triangle consists of one original copy edge and one of its own tips, so there is no four-clique. All edges touching $U$ are supported and $U$ is safe. Take $D=U$. Any safe exterior selection uses classes in an independent set of $H$. In each hit copy one may still return an independent $s$-set, and each unhit copy returns in full. Thus the exact uniform guarantee is
$$
                          k=qn-t(n-s).                               \tag{6}
$$
Taking all tips of a maximum independent collection of classes attains equality. The actual cap drop equals (6) too. Indeed a maximum selection containing a tip class in part can fill every partly selected bundle of identical tips. If it omits an entire bundle of a hit class, dropping the selected vertices of that copy and filling the class gains at least $L-n>0$. Hence a maximum uses complete classes. Each used class gains $L|E(F)|$ and loses $n-s$ from the region, so the original cap is $tL|E(F)|+k$. After deleting $U$ the intrinsic cap is $tL|E(F)|$.

In contrast **any fixed return anywhere in the graph at total payment at most $qn$ has size at most $qs$**. Even if only intrinsic exterior survivors need to be served, singleton survivors suffice for this upper bound. A returned tip has more than $qn$ bare neighbours in another class and cannot coexist with every unpaid singleton. Returning both ends of a copy edge would require paying for all $L$ tips. Hence a fixed return lies in $U$ and is independent in each copy. The bound is attained by paying $U$ and taking fixed independent sets. It applies also to any composition producing one common set of returns for all exterior survivors.

Choose $F,H$ from triangle-free Ramsey graphs with independence ratios tending to zero, dropping any isolated vertices (at most the independence number) if needed. Then the adaptive guarantee is $(1-o(1))|D|$ and the best fixed guarantee is $o(|D|)$. Here the simultaneous choice of active classes is decisive. Treating every possible tip as present forces the fixed bound.

This control has a large independent reservoir and is far below first-failure order. For instance the cap is at least $tL|E(F)|$ while order is at most $2qL|E(F)|$, so the ratio of order to Ramsey order tends to zero for $F=H$ from [Ramsey growth](RankLoss.md) and $L=qn+1$. It separates the mechanisms. It does not establish that a least failure supplies a region violating the joint price. [Finite checks](active_tip_prices.py) test the edge price and the adaptive construction.
