# Forcing prescribed subsets inside one obstruction

[SpanningRows](SpanningRows.md) forces individual vertices to occur in every obstructing list at the priority opening. Here we prescribe a set to include and a set to avoid. Avoidance is exact. The inclusion loss is at most the log of the list size divided by a price determined by conflicts between packets of contacts. **All prescriptions use the same list.** In particular, disjoint pivot neighbourhoods with bounded packet conflict degree force exponentially large cores. No bound on the number of physical edges between two packets is needed.

There is also a test for overlapping neighbourhoods. A strict inequality installs a single improving row. In the maximum-order version with no opening it adds one vertex.

## 1. Two settings

A safe set in a four-clique-free graph avoids bare edges and triangles. Use a graph $H$ of safe rank at most $C$ and a list $\mathcal A$ of safe $C$-sets in $H$. A row $R$ blocks $T$ if $T$ contains an isolate of $H[R]$ or both ends of one of its edges. Use only rows safe in $H$. Their mark charge $p(R)$ is the number of nonisolates in $H[R]$.

Say the list resists a budget $b$ if no row with $p(R)\le b$ blocks the list. This condition holds in both settings below.

* If $H$ has maximum order at cap $C$, take $b=|H|$ and the full list of maxima, or any resisting sublist. A blocking row on the full list adds a site with that neighbourhood at the same cap.
* In the graph $G$ of [SpanningRows](SpanningRows.md), take a marked vertex $v$, $H=G-v$ and $b=m(G)-m(H)-1$, counting marked edges by $m$. Every core for the singleton opening resists $b$. A blocking row on the full list restores the order and strictly reduces marks.

Both operations work because the row sees no triangle and supplies no tip to a bare edge in $H$. With the site selected the row test is exact. The second setting only spends the strict mark budget. Its rows remain safe in $G$. No edge-count tie is necessary.

## 2. A probability bound for simultaneous contacts

A packet is a safe row with some designated tests, each a singleton isolate or an edge of that row. Take a finite indexed family of packets. Use a graph $J$ on the packets such that for every independent subfamily the union is safe in $H$, has charge at most $b$, and preserves its designated tests. For example one can forbid overlap and all physical contacts across packets, provided the sum of the individual charges fits. Section 3 allows contacts within a pivot neighbourhood for free.

Give each packet $i$ positive activity $a_i$. Draw an independent set with probability proportional to the product of its activities, including weight one for the empty set. Put
$$
 q_i=\frac{a_i}{a_i+\prod_{j\in N_J(i)}(1+a_j)}.
$$
For any packet set $D$,
$$
 \Pr(\text{miss all of }D)
 =\frac{Z(J-D)}{Z(J)}
 \le\prod_{i\in D}(1-q_i),                                      \tag{1}
$$
where $Z$ sums the weights of independent sets. Indeed conditioning on previously missed packets just deletes them. In the current graph $K$ the odds of including $i$ are
$a_i Z(K-N_K[i])/Z(K-i)$. Forgetting the neighbours of $i$ shows that the denominator is at most $Z(K-N_K[i])\prod_{j\in N_K(i)}(1+a_j)$. Multiply conditional miss bounds in any order. There is no independence assumption between hits.

For a test $T$, put in $D(T)$ every packet with a designated test contained in $T$. A resisting list must have the sum of the ratios in (1) over its **distinct** $D(T)$ at least one. Indeed otherwise some union blocks the list. Even inclusion-minimal $D(T)$ suffice. The product bound gives a test without computing partition functions.

## 3. Prescribing the pivot trace

Take independent pivots $A$ in $H$ with disjoint neighbourhoods $N_i$. Suppose $\sum_{i\in A}g_H(i)\le b$ where $g_H$ counts marked degree. In the maximum-order setting the inequality is automatic by disjointness.

At each pivot partition the following **tests**, with no restriction on splitting a connected component of the link, into packets.

* Singleton bare neighbours.
* Edges within $N_i$, representing triangles through $i$.

The packet row is the union of its tests. Different packets at the same pivot may share vertices. Every singleton is isolated even in the full link. Each row is safe since all its edges have the pivot as tip. Between different pivots put a conflict in $J$ whenever the packet rows have a physical edge between them. Then Section 2 applies, since every retained nonisolated point is a marked neighbour of its own pivot. One may also use fewer conflicts if the union requirements are verified.

Write $\eta_i$ for the smallest $q$ of the packets of pivot $i$, using one if there are none. For $S\subseteq A$ include $A-S$ as row isolates and draw packets only at pivots of $S$. These isolates have no contact to the packets by neighbourhood disjointness. For $I(T)=A\cap T$ only $I(T)\subseteq S$ can pass. Every $i\in S-I(T)$ has a blocker in $T$, by maximality. Hence (1) gives the simultaneous inequalities
$$
          1\le \sum_{T:I(T)\subseteq S}
                       \prod_{i\in S-I(T)}(1-\eta_i)
                        \qquad(S\subseteq A).                      \tag{2}
$$
One may first remove duplicates of the full record $(I(T),D(T))$. For each fixed prescription one can further compress the survivors as in Section 2 on the remaining packet graph.

**Inclusion and avoidance.** For every prescription $S$ there is a member with $I(T)\subseteq S$ and
$$
          \sum_{i\in S-I(T)}-\log(1-\eta_i)\le\log m_S,
$$
where $m_S$ counts the distinct surviving full records. A price of infinity forbids that omission. In particular all zero-conflict pivots can be requested exactly by taking activities to infinity.

**Size of a core.** Weight (2) by $\prod_{i\notin S}\eta_i$ and sum over $S$. Each full record contributes exactly one on the right, since a pivot outside $I(T)$ contributes $\eta_i+(1-\eta_i)$. Thus the number of distinct full records is at least
$$
                         \boxed{\prod_{i\in A}(1+\eta_i)}.            \tag{3}
$$
With maximum packet degree $\Delta\ge2$, activity $1/(\Delta-1)$ gives $\eta_i\ge 1/(1+e\Delta)$ by $(1+1/(\Delta-1))^{\Delta-1}\le e$. At degree one take activities to infinity for $\eta_i\ge1/2$. At degree zero (3) is $2^{|A|}$, attained by disjoint edges, with one endpoint per edge used as a pivot. The maxima are the binary choices. To see that every one is necessary, use its complementary choice as an independent row. This sharpness example is below Ramsey order.

Unlike the full-order construction in [DirectedRows](DirectedRows.md), (2) applies to **every resisting sublist** in the marked opening. It can require many different witnesses even when the original graph is held fixed and no edges among pivots may be installed. It does not imply the directed blocker pattern of that construction.

## 4. Shared physical contacts

For arbitrary independent $A$ with possibly overlapping neighbourhoods use the following free version. Fix $S\subseteq A$, pin $A-S$ as isolates and put
$$
             U=N_H(S)-N_H(A-S).
$$
Use singleton packets on $U$ with $J=H[U]$. These are unmarked rows, so no degree or mark budget at the pivots is needed. Write
$$
 d_S=C-\max_{B\supseteq S}|B|
$$
over safe $B$ of $H$. For $T$ avoiding $A-S$ one has
$$
 |T\cap U|\ \ge\ |S-I(T)|+d_S-
               |T\cap N_H(S)\cap N_H(A-S)|.                         \tag{4}
$$
Indeed deleting $T\cap N_H(S)$ permits all of $S$ to join the remainder, keeping the already present pivots. The last term counts the same physical point only once. Let $q$ be any common lower bound from (1) on $U$, with $0<q<1$. Then some surviving $T$ satisfies
$$
 |S-I(T)|+d_S
 \le |T\cap N_H(S)\cap N_H(A-S)|
         +\frac{\log m}{-\log(1-q)},                                \tag{5}
$$
where $m$ counts distinct inclusion-minimal traces $T\cap U$ on the surviving list. Apply (1) to these traces and use (4) on a member realising the cheapest trace. The same $T$ pays all terms. Alternatively a strict upper bound below one on the sum in (1) gives an actual independent row.

## 5. Exact prescriptions by one exchange per pivot

There is a deterministic alternative to paying for the size of the list. Keep arbitrary overlaps. For a prescribed $S\subseteq A$ choose a safe row of charge at most $b$ including $A-S$ as isolates. For each $i\in S$ allow one point $x_i\in N_H(i)$, or none. Require that every original blocker at $i$ in $H$ either contains $x_i$ or contains a row test.

Then **some member of the resisting list can be changed to a maximum meeting $A$ exactly in $S$**. More precisely, take any member $T$ passing this row, which exists by resistance. It avoids $A-S$. Each missing $i\in S$ has a blocker in $T$ and every such blocker contains $x_i$, so $x_i\in T$. The missing pivots have distinct payment points, since a collision would allow inserting two after removing one. No payment is a pivot. Thus the replacements
$$
         (T-\{x_i:i\in B\})\cup B,\qquad B\subseteq S-T,
$$
are simultaneous safe maxima, by independence of $A$. The resulting sets may lie outside the chosen core. Conversely, if the pattern is impossible even among all maxima then this row blocks the list and pays for the operation in Section 1. This uses the exchange principle of [ExchangeCubes](ExchangeCubes.md) with pins and a mark budget.

One sufficient condition gives **all** $2^{|A|}$ patterns with a single preprocessing step. Suppose $\sum g_H(i)\le b$. Form Boolean variables for physical points of $N_H(A)$, true for removal.

* Require removal of every shared point.
* For each edge joining two private points of different pivots require removal of at least one endpoint.
* In each neighbourhood forbid removal of any two distinct points.

This is 2-SAT. If satisfiable, take the surviving neighbours of the requested pivots together with the pins. Distinct surviving neighbourhoods are disjoint and anticomplete, and each pin misses them. All original blockers away from the at most one omission per pivot still contain row tests. Hence the family of intrinsic maxima shatters $A$. For example, with disjoint neighbourhoods and at most one crossing edge per pivot pair, it suffices that each component of the interacting pivot graph has at most one cycle. Orient trees away from a root or away from the cyclically oriented cycle, and delete the endpoint on the receiving side. The Boolean test also permits dense stars of crossings cleared by one point.

[Finite checks](packet_law.py) test the laws by direct installation. What remains open is forcing a low-conflict packet structure or a cheap overlap term with few enough records in an actual least failure. Large cores alone are consistent with the earlier spanning requirement.
