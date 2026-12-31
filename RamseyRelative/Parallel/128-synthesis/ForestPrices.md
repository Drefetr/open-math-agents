# Carrying copy prices through greedy deletions

The [pool bound](PoolOrder.md) already puts every fully eligible pool below the proposed Ramsey price. Here we use a price that can be truncated and can depend on earlier requests. The new point is that **a forest of marked interactions between copies costs no extra marks**. In particular, a missed vertex that resists joining a maximal list must close a cycle in one of its trees. One list can be grown along the entire deletion sequence.

## 1. The mark bill for a multiset

Use the maximum-order, minimum-mark graph of [MarkedDepth](MarkedDepth.md) at a least failing cap $C$. Its order is $n=L(C)>M(C)$, where $M$ is triangle-free Ramsey order. In a four-clique-free graph safety excludes triangles and bare edges, and $m$ counts edges in triangles. After $k\ge1$ greedy deletions of a current maximum marked degree vertex let $H$ be the nonempty remainder. Write $g_i$ for marked degrees there, $D=\max g_i$ and $\ell=m(G)-m(H)\ge kD$, with $\ell>0$. The inequalities follow by monotonicity, since $G$ has a triangle.

For nonnegative integer multiplicities $h_i$ put $r=\sum h_i$. Require
$$
                 |U|+h(U)\le C\qquad(U\text{ safe in }H).          \tag{1}
$$
Use intrinsic conflicts throughout. The interaction graph $J$ has one vertex for each extra copy and all edges between copies whose labels form a marked edge of $H$. Bare adjacencies are free. Write $\beta=|E(J)|-r+c(J)$, counting isolated vertices as components. Let $p$ count components having some label with a marked neighbour **outside** the support of $h$.

Then $r\le k$, and at $r=k$ we necessarily have
$$
          \boxed{\quad \beta\ \ge\ \ell-kD+
                       \sum_i h_i(D-g_i)+p .\quad}                  \tag{2}
$$
**In particular a forest always gives $r\le k-1$.** This includes repetitions, arbitrary bare contacts and arbitrary stars of marked contacts.

### Proof

Ordinary complete blow-up projects safe sets to safe sets, giving $r\le k$ by maximum order. To save marks, use the following weighted step. Give each original point weight $1+h_i$, with weighted safe rank at most $C$. While an original $i$ has weight at least two, decrease its weight by one and introduce a weight-one copy on its current open neighbourhood, optionally omitting one contact to a **current weight-one** point.

No old bare edge gets a tip and no four-clique arises. A safe selection containing the copy and $i$ can simply drop the copy at the previous weights. If it misses $i$, drop the copy, discard the omitted neighbour if present and insert $i$. This is safe since retained bare neighbours would be bare contacts to the copy and retained blocking pairs would make triangles. The previous weight of $i$ covers both losses. Selections missing the copy need no change. Thus the weighted cap persists.

Root a spanning tree in each component of $J$, using a label witnessing the definition of $p$ whenever possible. Process parents first. Each nonroot omits its edge to its parent copy. Each of the $p$ designated roots omits the indicated old outside contact. All these targets have weight one. The parent edge is available because earlier copies have kept their contacts to all original support labels. The output is a subgraph of the complete blow-up, so its added marks number at most
$$
             \sum_i h_i g_i + |E(J)|-(r-c(J))-p .
$$
Indeed each omitted edge was marked in the complete blow-up, and deleting edges cannot create marks. This proves (2) by minimal markedness.

If $J$ is a forest, a label incident to a marked interaction has a triangle tip outside the support, since otherwise three copies form a triangle. An isolated copy with positive marked degree also has an outside marked neighbour. Thus either $p>0$ or all copied degrees vanish. In the latter case the bill is zero, below $\ell$. This proves strictness.

## 2. A residual Ramsey price and conditional witnesses

Start with any feasible forest list $h$, put $s=k-r\ge1$, and define
$$
                 d_h(U)=C-|U|-h(U).
$$
Suppose a pool $A$ satisfies $d_h(U)\ge\min(s,|U\cap A|)$ on every safe $U$. Every $s$ distinct labels from $A$ must create a cycle when appended to $J$, by Section 1. In fact their enlarged list must satisfy (2).

Delete from $A$ all marked neighbours of the support, leaving $A_0$. In the marked graph on $A_0$ every induced forest has order at most $s-1$. For $s\le2$ this gives $|A_0|\le s-1$. For $s\ge3$ and $|A_0|\ge s$ even an independent set of $s-1$ in that marked graph is impossible, since one more point gives a star plus isolates. When $H[A_0]$ is triangle-free this gives
$$
                        |A_0|\le M(s-2).
$$
Still assuming $s\ge3$ and $|A_0|\ge s$, an intrinsically safe set of $H[A_0]$ induces a triangle-free graph. Its size is at most $M(s-2)$ by the same independence bound, and at most $\max(s-1,C-s)$ by the price. Hence for $b=\min(M(s-2),\max(s-1,C-s))<C$ we have $|A_0|\le M(b)$ by smaller-cap comparison.

In particular for an initially empty list and a pool of size at least $k\ge3$ priced through $k$, if the pool is triangle-free we get $M(k-2)$ in place of the linear-price bound $M(k)$. Even for a general pool this improvement applies to every triangle-free part. The price through the intrinsic rank alone in [PoolOrder](PoolOrder.md) need not reach $k$. Its nonlinear bounds remain useful.

**When the price stops one short.** Suppose only $d_h(U)\ge\min(s-1,|U\cap A|)$. For every $s$-sample whose addition preserves the forest, some safe $U$ contains the entire sample at residual deficit exactly $s-1$. Otherwise the enlarged list satisfies (1). Thus if $I$ consists of $s-1$ independent points in the marked graph on $A_0$, **every** other point of $A_0$ must occur with this fixed $I$ at that conditional depth. The witnesses may vary with the point. In particular no bare contact from $I$ into $A_0$ is possible when $|A_0|\ge s$. This covers the borderline intrinsic rank $k-1$ for a fully eligible pool with empty initial list. If its price at $k-1$ is strictly above $k-1$, the full $k$ test already applies.

There is a sharper conclusion without any pool hypothesis. Extend $h$ by single requests until no feasible forest extension remains. Use $h,r,J$ now for the resulting list. For every vertex $y$ either

* some safe set $U$ containing $y$ has $|U|+h(U)=C$, or
* $y$ has marked contacts to two copy positions in the **same tree** of $J$.

Indeed these are exactly the two ways a unit request can fail, by integrality and the unique path in a tree. Thus at most
$$
             \left\lfloor\tfrac12\sum_i h_i g_i\right\rfloor       \tag{3}
$$
vertices lack a tight witness. The two positions can repeat a label. One may discard all isolated copies from this incidence count.

**Conditional depth.** Begin with $a$ copies of a vertex $x$ missed by $a=C-\max_{U\ni x}|U|$ ranks, using safe sets of $H$. This is feasible. No further copy of $x$ can enter. Write $q=r-a\le k-1-a$. Every $y$ of deficit greater than $q$ outside the cycle exception occurs with $x$ in a safe selection of size at least $C-a-q$. Indeed a tight set missing $x$ spends at most $q$. More generally for any sublist of mass $b$, a tight witness through $y$ of deficit $a_y$ must contain at least $a_y-(r-b)$ positions of that sublist, counted with multiplicity. These are simultaneous requirements on one witness for that $y$.

For the conditional conclusion alone, even the cycle exception can be removed at the cost of one rank. Saturate the initial $a$ copies using (1) alone. At most $k$ positions enter, so **every** $y$ of deficit greater than $k-a$ occurs with $x$ at size at least $C-k$. Section 1 identifies what must obstruct the saving of that last rank.

## 3. A single list over all prefixes

Fix the greedy chain through $K$ deletions and reserve the labels of $H_K$. Start empty. At each prefix $j=1,\ldots,K$ keep the earlier list and saturate by feasible forest extensions among reserved labels. This is possible because every safe set after deletion was safe before it and marked interactions only disappear. Thus
$$
               0\le r_1\le\cdots\le r_K,\qquad r_j\le j-1 .
$$
At every prefix all reserved labels outside (3) have the tight witnesses above. Throughout an interval with unchanged list, any such witness at the last prefix works unchanged at every earlier prefix of the interval.

There is also an exact constraint on growth. Let $U$ be tight at prefix $i$, let $Y$ be the subsequent deletions through $j$, and write $w=h_j-h_i$. On $U-Y$ form the graph $F$ of formerly marked edges losing every tip by prefix $j$. Then
$$
          w(U)\ \le\ |Y\cap U|+
                 \tau_{1+h_j}(F),                                  \tag{4}
$$
where the cover cost uses the indicated vertex weights. Indeed removing a cheapest cover leaves a safe set at $j$, and no reserved weight is deleted. Apply (1) and subtract the earlier equality. This uses all later requests on the same trace. In particular every earlier tight witness through a newly requested label must be hit or lose a support. When $F$ is empty, later positions in that witness require distinct deleted vertices there.

The argument still permits the list to stay empty if maxima keep covering the reserved labels. It gives no lower bound on the number of lost tight witnesses, and a large list can also be stopped by repeated contacts inside one tree. Thus neither a universal gain nor a finite endpoint follows.

[Finite checks](forest_prices.py) exercise the weighted construction, including cyclic lists, and the prefix inequalities. This is a paper proof.
