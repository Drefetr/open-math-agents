# Spending the mark saving on simultaneous returns

Choose the opening by repeatedly removing a vertex of largest current marked degree. At this opening we can run a recovery test with exactly as many sites as deleted points, including when a full copy would tie the mark count. This has two consequences.

* With $k$ deletions every vertex has deficit at most $k-1$. At equality a whole list of prescribed vertices can be forced into **one** selection of size $C-k+1$, with no separation or independence condition on the list. This comes from using separate sites with no edges between them.
* At the ceiling the two-site obstruction of [TipRecords](TipRecords.md) acts on **every** pair of vertices missed by the maxima of the remainder, without a preliminary pool price. Their common-neighbour requirement grows with the sum of their deficits. One below the ceiling an extra family of conditional selections enters the same test.

All ranks and witnesses in the statements use the actual induced remainder. This is a paper argument.

## 1. A common opening and a test with $k$ sites

At the least failing cap $C$ choose a four-clique-free graph $G$ of maximum order $n=L(C)>M(C)$ and then minimum number of marks. Here $M$ is triangle-free Ramsey order, marks are edges in triangles, and safety excludes triangles and bare edges. The graph has a mark. Take any prefix of $k\ge1$ deletions as above, recomputing marks after each step and leaving a nonempty $H$. Write
$$
 g(v)=\deg_{\rm marked,H}(v),\quad D=\max_v g(v),\quad
 \ell=m(G)-m(H),\quad d(U)=C-|U|,\qquad
 a_v=\min_{U\ni v}d(U),\quad a=\max_v a_v,
$$
where $m$ counts marks and minima use safe sets of $H$. Since marked degrees never increase on deletion,
$$
                         \ell\ge kD,\qquad \ell>0.                    \tag{1}
$$
Everything below needing the mark saving works for any opening satisfying (1).

Put a triangle-free graph on $k$ new sites. Give each site a row contained in one open neighbourhood of $H$, with adjacent rows disjoint, and attach the site exactly to the row. The row is triangle-free, all its internal edges already have the centre as a tip, and every site edge stays bare. Thus there is no four-clique or change of old marks. A row costs the number of its nonisolated points, at most the marked degree of its centre.

Use one row costing strictly below $D$ if $D>0$, or allow all full costs when $\ell>kD$. The new graph has fewer marks at order $n$. Consequently there is a safe selection of size $C+1$ with old part $U$ and $j\ge1$ independent sites, where
$$
                             d(U)=j-1.                              \tag{2}
$$
Every selected site requires $U$ to avoid its row isolates and take no edge of its row. A **full** row at $v$ is $N_H(v)$. It implies $U\cup\{v\}$ is safe, hence $a_v\le j-1$, with $v\in U$ mandatory if $a_v=j-1$. A row at $v$ omitting just one neighbour also implies $a_v\le j-1$, by discarding that neighbour if necessary and inserting $v$. This is the [one-point exchange](MarkedRequests.md#4-consequences-at-first-failure-order). For the saving one can always use a row at any specified centre, omitting one marked neighbour when there is one and otherwise keeping the full row. Call this a discounted row.

Using $k$ rows at the same vertex with one discounted gives $a\le k-1$. More generally, take **any** $k$ labels with repetitions, using no edges between sites and discounting one row. Some $j$ labels by position have deficits at most $j-1$. If one of their full rows is at equality, $U$ contains that label. It then contains **every** selected full-row label, since inserting any missing one would improve the selection through the equality label. Individual compatibility suffices here even if simultaneous insertion would fail.

## 2. Forcing a prescribed set at the largest deficit

Suppose $a_x=k-1$ and $k\ge2$. Prescribe distinct other vertices $y_1,\ldots,y_s$ with
$$
                       s\le k-2,\qquad a_{y_i}\ge i.                 \tag{3}
$$
There is a safe $U$ of size $C-k+1$ containing $x$ and all the $y_i$. Use a full row at each $y_i$ and fill with $k-s$ rows at $x$, one discounted. If $j<k$, no $x$ site is selected and a selected $y_i$ must have $i\le j-1$, too few. Thus all sites occur. At least one $x$ row is full and at equality. Apply Section 1.

This also works with $k+1$ sites, bound $a_x=k$, $s\le k$, size $C-k$ and no discount after **arbitrary** $k$ deletions, by maximum order. In that version all rows may be full.

**A stronger set bound.** For the greedy opening let $X_i=\{v:a_v\ge i\}$. When $k\ge4$, any two distinct points of $X_1$ occur together either in a safe $(C-1)$-set or in a safe $(C-k+1)$-set through $x$. A pair including $x$ follows from (3). For two others, use their two full rows and fill with $k-2$ rows at $x$, one discounted. If no row at $x$ occurs, both other rows must occur since neither label can accompany a maximum. The deficit is one, forcing equality at both. Otherwise all sites occur and the full row at $x$ forces the pair as before. Thus there is no bare edge inside $X_1$.

When $k\ge5$, $X_2$ is safe and $|X_2|\le C-k+1$. In fact there is no triangle inside $X_1$ with at least two points in $X_2$. For such a triple through $x$ use (3) on the other two. Otherwise give the three points full rows and fill with rows at $x$ as before. Without an $x$ site, $j=1$ and $j=2$ are impossible. At $j=3$ a label of deficit at least two forces equality and all three into the old selection. With an $x$ site the full row at $x$ does the same. Either case contradicts the triangle. The size bound uses $x\in X_2$. The sets guaranteed for different lists may differ.

The following pool statements require only (1), with no assumption on $a$.

**Relation to the pool test.** If an independent set $I$ of $k$ vertices in $H$ satisfied $d(U)\ge |U\cap I|$ for all safe $U$, one could use its $k$ rows with one discount. The selected $j$ labels could all be inserted, paying at most one omission for the discounted label when missing. If it is already present no payment is needed. Independence ensures the payment never removes a requested label. This contradicts (2). Thus the tight linear case of [PoolOrder](PoolOrder.md#1-the-competitor-screen-and-its-scope) with intrinsic pool rank $r=k$ and $|A|\ge k+1$ is impossible here. Indeed [CommonWitnesses](CommonWitnesses.md#2-distinct-actual-witnesses-for-disjoint-requests) makes $A$ safe in $H$ at zero slack. Then $H[A]$ is triangle-free so its intrinsic rank is its independence number.

There is an intermediate version of [CompletionVetoes](CompletionVetoes.md). For $k\ge2$ take independent $F$ of size $k-1$ satisfying $d(U)\ge|U\cap F|$. Add one discounted site at each member with no site edges. This graph $Q$ has order $n-1$ and cap $C$ by simultaneous restoration, now paying one point per missing label. It has **every vertex in a maximum**. Indeed if $D>0$, at least $kD-(k-1)(D-1)=D+k-1$ marks remain available before reaching $m(G)$, and the maximum marked degree in $Q$ is at most $D+k-1$. One more discounted row at any vertex forces the required maximum by (2) and the exchange in $Q$. If $D=0$ then $Q$ has no marks and the same argument works.

More generally suppose (1) of CompletionVetoes holds through $k-1$ on $A\supseteq F$ with no cap shift. Require the omitted neighbours to lie outside $A$. For each unused $z\in A-F$ a maximum in $Q$ through $z$ must use all $k-1$ sites. Otherwise, with $j<k-1$ selected sites, insert their missing labels. The restoration then has size at least $C-j$ and contains $j+1$ pool labels, impossible. With all sites selected this gives a completion through $F\cup\{z\}$ at size $C-k+1$. One may additionally attach the bare veto lists of CompletionVetoes whenever the withdrawals still give the indicated discounts and avoid $A$. This uses one fewer copied point than the deletion bill.

## 3. Moving the two-site test to exact maxima


Take a deepest vertex $x$, so $a_x=a$. Consider two ranges.

* **Ceiling:** $a=k-1$, $k\ge3$. Let $\mathcal W$ be all safe $C$-sets of $H$.
* **One below:** $a=k-2$, $k\ge4$. In addition to the safe $C$-sets, include in $\mathcal W$ all safe $(C-a)$-sets through $x$.

For **every two disjoint neighbourhood rows**, some $T\in\mathcal W$ is compatible with at least one row. Here compatibility means avoiding isolates of the row and taking no edge within it.

Indeed put $k-2$ independent sites on the neighbourhood of $x$, one discounted. There is also a full row in the one-below range. Put two adjacent sites on the prescribed rows with no edges to the first group. This is a $k$-site test. With no first-group site the old part has size $C$. Otherwise $d(U)\ge a$ and $d(U)=j-1\le k-2$. This is impossible at the ceiling. One below it requires all first-group sites and one of the two adjacent sites. The full row forces $x\in U$, as claimed. This last possibility cannot simply be discarded. In the ceiling range the test in particular forces $H$ to have rank $C$.

For each $y$ put $b_y=a_y$ at the ceiling. One below, use
$$
   b_y=\min\left(a_y,\ C-a-\max\{|T|:T\text{ safe in }H,\ x,y\in T\}\right),
$$
with an empty maximum giving infinite conditional deficit. Consider distinct $y,z$ with $b_y,b_z>0$. One below, assume also $x\notin D_{yz}=N_H(y)\cap N_H(z)$. Then
$$
         \boxed{\quad |D_{yz}|\ge b_y+b_z+1.\quad}                   \tag{4}
$$
At the ceiling this has no condition involving $x$. In particular every other vertex missed by the maxima has at least $k+a_z$ common neighbours with $x$ (taking $y=x$).

**Actual witnesses.** Split $D_{yz}$ arbitrarily into losses at $y,z$. Use all remaining contacts at each. The two rows are disjoint. For the compatible side $i$, $T$ misses $i$ and every blocker of $i$ on $T$ meets the losses there. Indeed any retained bare contact is isolated, and a retained blocking pair is an edge. A set of lost contacts hitting the blockers has size at least $b_i+1$, since inserting $i$ after removing them yields an ordinary selection through $i$, or a conditional one still containing $x$. In the latter case the common points avoid $x$ by hypothesis.

For each split choose just one compatible side and witness, and record any inclusion-minimal hitting subset of its losses in $T$. For each $i$ let $D_i$ be the union of its records over all splits. Even $|D_y\cap D_z|\ge b_y+b_z+1$. Otherwise allocate the intersection with at most $b_i$ losses to each $i$, and give all other points as losses to a side where they have no record. This contradicts the record at this very split. Thus (4) counts only points actually selected and needed on both sides, possibly in different witnesses.

**Sharp active lists on edges.** Suppose $yz$ is an edge. The common points are independent, and neither endpoint lies in the chosen $T$. For a compatible side $i$, each blocker on $T$ meets $D_{yz}$ in exactly one point. It is a pair, since common neighbours cannot be bare neighbours of either endpoint. Thus the record is determined by $i,T$ alone. Each point of $D_y\cap D_z$ has a further neighbour on each side inside its link, as in [TipRecords](TipRecords.md#1-statement).

Write $R=D_y\cap D_z$, $r=|R|$. As before give every point outside $R$ as a loss to a side where it is unused. On $R$ give any $r-b_z$ points as losses to $y$. The recorded side has to be $y$ and its record lies in those points. Counting the sets of size $r-b_z$ covered by a single record gives at least
$$
             \frac{\binom{r}{b_z}}{\binom{r-b_y-1}{b_z}}
$$
different $y$-witnesses, and the reverse bound holds as well. At equality in the active bound $r=b_y+b_z+1$, **every** $(b_y+1)$-subset of $R$ occurs as the entire record of a $y$-witness. At the ceiling that witness has disjoint blockers pairing all these points into $T-D_{yz}$. Indeed the blockers form a bipartite graph with cover number at least $b_y+1$ and that many participating common points, so use matching-cover duality.

**Exponential trace cost at the ceiling.** For any $y$ of positive deficit, take both rows from its neighbourhood and split that neighbourhood uniformly by independent fair bits. On each actual maximum $T$, the blockers at $y$ have transversal number at least $a_y+1$. A maximal disjoint packing therefore has at least $\lceil(a_y+1)/2\rceil$ blockers, each of size one or two. The probability a given side misses every whole blocker is at most $(3/4)^{\lceil(a_y+1)/2\rceil}$. Compatibility implies this event. Taking a union bound over both sides and the distinct traces $T\cap N_H(y)$ gives at least
$$
                 \tfrac12(4/3)^{\lceil(a_y+1)/2\rceil}
$$
different traces of **exact maxima**. This uses the sampling step of [SplitNeighbourhoods](SplitNeighbourhoods.md) with a two-site test regardless of the opening size.

## 4. General deficit test and Ramsey scale

For $1\le b\le a$, use $a-b$ first-group sites at $x$ and a triangle-free template on $k-a+b$ sites of independence at most $b$. Assign each colour class a neighbourhood row, disjoint on adjacent colours. With $a>b$ take a discount in the first group. For $a=b$ require a saving among the template rows or $\ell>kD$. Then some safe $U$ of deficit below $b$ is compatible with a template row. In fact an excess using the first group would need deficit at least $a$ but uses at most $(a-b)+b=a$ sites. This is a mark-sensitive version of [LayeredRecovery](LayeredRecovery.md).

In particular take $b<a$ with $M(b)\ge k-a+b$. Restrict a triangle-free Ramsey extremizer to the required order. Its maximum degree is at most $b$ by neighbourhood independence, so $b+1$ colours suffice. Randomly partition $N_H(x)$ into $b+1$ rows as above. On each safe $U$ of deficit below $b$, hitting its blockers requires at least $a-b+2$ points. Each disjoint blocker is wholly in a given row with probability at least $(b+1)^{-2}$. Hence the number of distinct such traces on $N_H(x)$ is at least
$$
                 \frac{1}{b+1}\exp\left(\frac{a-b+2}{2(b+1)^2}\right).
$$
The relevant order inequality is $M(b)-b\ge k-a$, involving the gap to the largest individual deficit. The [closed-neighbourhood screen](RankLoss.md#1-the-price-through-a-vertex) still gives $M(a+1)\le k+C+1$, hence $k=O(\sqrt{C\log C})$ at either boundary. The results do not force a deep vertex, or rule out the required contact and trace families.

[Checks](marked_depth.py) test the installation, ordered-list inference and both outcomes of the two-site count. No general comparison or numerical endpoint is claimed.
