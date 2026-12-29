# The balanced five-constraint case

**Both cost patterns pay the entire order at $s=a-2$.** The proof works for arbitrary mixtures of crossing triangles and bare pairs. It allows both blocks to be noncolourable. The main tool is a triangle-free construction with one more vertex than the ordinary matching merge.

Write $M(r)$ for the maximum order of a finite simple triangle-free graph of independence at most $r$, with $M(0)=0$. We prove the following independently of the safe-set conjecture.
$$
 \boxed{\displaystyle M(p+q)\ \ge\ M(p)+M(q)+p+1
       \qquad (1\le p\le q,\ q\ge3).}                            \tag{B}
$$
In particular $M(q+1)\ge M(q)+4$ for $q\ge3$ by $p=1$ and $M(1)=2$. No consecutive gap is assumed. Section 4 gives the separator proof using (B) directly, without even invoking its consecutive-gap corollary.

## 1. Preparing the two graphs

Recall the [ordinary matching construction](../../Traces/Live.md). For independent anchors $x_i$ in one triangle-free block and $y_i$ in the other, join each matched pair and add independent vertices $f_i$ with rows the unions of the two original open neighbourhoods. There is no triangle. To recover an independent set in the disjoint union, replace each selected $f_i$ by **either unused mate** of its pair. At least one is unused. Neither has a neighbour in the selected set within its original block, and different replacements are compatible by anchor independence. This works for arbitrary independent anchor sets of the same size. The choice of mate will matter below.

Taking one pair with a new edge repeatedly from $M(1)=2$ gives $M(r)\ge3r-1$ for $r\ge1$. This preliminary estimate uses only the ordinary construction.

Choose disjoint triangle-free graphs $P,Q$ of orders $M(p),M(q)$ and least edge counts at the respective budgets. Their independence numbers are exactly $p,q$, since otherwise we could add an isolate. Both have edges. **Every edge is critical** for independence, since removing an edge preserves triangle-freeness. In particular deleting any edge in the rank-$r$ graph produces an independent $(r+1)$-set containing both endpoints. The other $r-1$ vertices are independent and avoid both open neighbourhoods in the original graph.

Pick an edge $ab$ of $P$. We shall choose an edge $cd$ of $Q$ and two more points $z,w$ there. Use the following notation, with all neighbourhoods still original.
$$
\begin{aligned}
 P_0&=P-\{a,b\}, & A&=N_P(a)-\{b\}, & B&=N_P(b)-\{a\},\\
 Q_0&=Q-\{c,d\}, & C&=N_Q(c)-\{d\}, & D&=N_Q(d)-\{c\},\\
 T&=V(Q_0)\setminus(C\cup D), & R&=N_Q(z)\cap T, & S&=N_Q(w)\cap T .
\end{aligned}
$$
Here $C,D$ are local row names, separate from the host cap and deletion set in §4. All six rows are independent. We have $A\cap B=C\cap D=\varnothing$.

**Choice of the edge and the two points.** We need $z,w$ distinct in $C\cup D$ with $R\cap S=\varnothing$.

* If $Q$ has a four-cycle, choose $cd$ on it and let $z,w$ be its other two vertices. They are adjacent, so have no common neighbour.
* Otherwise choose a vertex $c$ of degree at least three, a neighbour $d$, and two other neighbours $z,w$ of $c$. A second common neighbour of $z,w$ besides $c$ would give a four-cycle. The degree is available because a triangle-free graph of maximum degree at most two consists of paths and cycles with independence at least two fifths of their order, whereas $|Q|\ge3q-1>5q/2$ for $q\ge3$.

In either case an independent set of $Q_0$ avoiding $C\cup D\cup R$ can gain **two** in $Q$. It lies in $T$ and avoids all neighbours of $z$ there. Add $z$ and the endpoint of $cd$ not adjacent to $z$. That endpoint exists since $Q$ is triangle-free and is free of neighbours in $T$. The same holds for $S$ with $w$. The two gains will be needed in separate cases.

## 2. Construction

Choose $p-1$ independent anchors $x_i$ in $P_0$ outside $A\cup B$ and $p-1$ independent anchors $y_i$ in $T$, possible by criticality at $ab,cd$ and $q\ge p$. Take no anchors for $p=1$. Apply the ordinary matching construction to $P_0,Q_0$ with these anchors, using the neighbourhoods in $P_0,Q_0$. Denote the result by $F$. Set
$$
 X_R=\{x_i:y_i\in R\},\qquad X_S=\{x_i:y_i\in S\}.
$$
They are disjoint. Add six vertices numbered $0$ to $5$. Use the cycle in order $0,2,3,1,4,5,0$ and the chord $01$. Their entire neighbourhoods in $F$ are given below. No new vertex sees an $f_i$.

| Site | Row in $F$ | Adjacent sites |
|---|---|---|
| $0$ | $A\cup R$ | $1,2,5$ |
| $1$ | $B\cup S$ | $0,3,4$ |
| $2$ | $C\cup X_S$ | $0,3$ |
| $3$ | $D\cup X_R$ | $1,2$ |
| $4$ | $A\cup C$ | $1,5$ |
| $5$ | $B\cup D$ | $0,4$ |

The graph on the six sites is bipartite with shores $034$ and $125$, using strings for sets of indices. Each row is independent in $F$. In rows $0,1,4,5$ the $P_0$ part contains no matched anchor. In rows $2,3$ the $Q_0$ part contains none. Thus the matching cannot give an internal row edge. Adjacent rows are disjoint. On $01$ use $A\cap B=R\cap S=\varnothing$, on $23$ use $C\cap D=X_S\cap X_R=\varnothing$, and on $45$ use $A\cap B=C\cap D=\varnothing$. For $02,05,13,14$ use the same separations and that $R,S$ avoid $C,D$ and the $x_i$ avoid $A,B$. This verifies triangle-freeness of the whole construction.

## 3. Independence and order

Let $I$ be any independent set and $L$ its set of sites. Retain its $F$ part, replacing every selected $f_i$ by an unused mate as in §1. The result is independent in $P_0\sqcup Q_0$ with size $|I|-|L|$. Any of $A,B,C,D$ missed before replacement stays missed, since the anchors avoid those four rows.

* For $L=\varnothing$ there is nothing to do. For a singleton site the old part avoids at least one entire endpoint row, so add its endpoint in $P$ or $Q$.
* Every independent pair misses a full endpoint row on **each** side. Add the corresponding two endpoints, one per side.

| Pair | $03$ | $04$ | $12$ | $15$ | $24$ | $25$ | $34$ | $35$ |
|---|---|---|---|---|---|---|---|---|
| Endpoints that can be added | $ad$ | $ac$ | $bc$ | $bd$ | $ac$ | $bc$ | $ad$ | $bd$ |

* The only independent triples are $034$ and $125$. There is no larger independent set of sites, as is also seen from the six-cycle.
* For $034$ the old set misses $A,C,D,R,X_R$. Whenever $f_i$ is selected and $y_i\in R$, refill it with $x_i$. This is possible because site $3$ excluded $X_R$. Use any unused mate otherwise. The restored $Q_0$ set still misses $R$, so it gains two points by §1. Add $a$ in $P$ as well.
* For $125$ the missed rows are $B,C,D,S,X_S$. Site $2$ makes the same choice possible for $y_i\in S$. Gain two with $w$ and its opposite endpoint in $Q$, and add $b$ in $P$.

In every case $P\sqcup Q$ therefore has an independent set of size $|I|$, proving $|I|\le p+q$. The construction has order
$$
        (M(p)-2)+(M(q)-2)+(p-1)+6=M(p)+M(q)+p+1 .
$$
This proves (B). The sets $X_R,X_S$ are essential to the stated lifting proof. Arbitrary refills could reintroduce a missed neighbour of $z$ or $w$.

### A direct four-point extension

For $p=1$ remove the entire $P=K_2$ and use no matches. The six rows reduce to $R,S,C,D,C,D$. In fact this operation applies to **any** triangle-free graph $Q$ containing a four-cycle or having maximum degree at least three. Only the choice of $cd,z,w$ and the six rows are needed. The six sites replace two old points at cost at most one in independence. This permits rewiring at the removed points. The two-site case recovers one endpoint in $Q$, and the three-site case recovers two vertices there. This argument needs no critical edge. The output contains a four-cycle, so it can be used again. The output in §2 also contains a four-cycle. Consequently
$$
 M(p+q+j)\ \ge\ M(p)+M(q)+p+1+4j\qquad(j\ge0,\ 1\le p\le q,\ q\ge3). \tag{B+}
$$

## 4. Balanced separators

Let $G$ be finite, simple and $K_4$-free with $S(G)\le 2a-1$, $a\ge2$. Suppose $U,V,D_0$ partition its vertices, with ambient safe ranks $a,a$ on $U,V$, and $|D_0|=a-2$. Put $u=|U|$, $v=|V|$. Assume the comparison at every smaller cap, meaning only that every $K_4$-free host with safe rank at most $r<2a-1$ has order at most $M(r)$. A top means an ambient-safe $a$-set in the indicated block. Write $t_U,t_V$ for the minimum hitting sizes of the two top families.

Assume there is a list of five crossing constraints (bare pairs or triangles in $U\cup V$) witnessing a violation for every pair of tops. Other constraints can be present. By [the trace count](README.md#counting-conflicts-rather-than-endpoints), $t_U+t_V\le6$. In the two requested cases equality holds. The five constraints are then disjoint and the minimum trace layers are complete. In detail, a trace records the indices whose entire local part is used. The two trace families cross-intersect. Their hitting numbers $h_U,h_V$ dominate the vertex hitting numbers, since one can take a point from each hitting index. There is a $U$ trace avoiding any given $h_U-1$ indices, and that trace hits every $V$ trace, so $h_V\le5-(h_U-1)$. Hence $h_U=t_U,h_V=t_V$. Every $h_U$ indices hit the $U$ tops and every $h_V$ indices occur as an exact $U$ trace. Reverse the sides for $V$. Two constraints sharing a vertex would save a point when realizing a hitting index set containing both on that side, since both costs are at least two.

Deleting a transversal from a block leaves ambient rank at most $a-1$. Intrinsic safety in an induced subgraph implies safety in the original graph. Thus the smaller-cap hypothesis gives $u-t_U,v-t_V\le M(a-1)$, and $u,v\le M(a)$. No boundary is transferred. For $a=2$, the full host has cap three and has a good signing by [Interface §2](Interface.md#2-prescribing-one-independent-row-at-small-rank). For $a\ge3$ use (B) at $p=a-1,q=a$.

**Costs $(2,4)$.** Exchange the blocks if needed so $t_U=2$. Then
$$
 M(2a-1)\ \ge\ M(a-1)+M(a)+a\ \ge\ (u-2)+v+a .
$$
This is exactly enough. The argument uses only the two-point hit on $U$.

**Costs $(3,3)$.** On $U$ select one representative per constraint. Every top uses at least three representatives and each triple lies in some top. The five representatives induce a triangle-free graph with all its edges ambient-marked. We show $M(a)\ge u+1$ on a genuine enlarged host.

* If three representatives are independent, add one point to $G[U]$ adjacent just to them. Its bare contacts hit every old ambient top.
* Otherwise the five induce a five-cycle. Indeed degrees are at most two by neighbourhood independence, and at least two since the non-neighbours of a vertex other than itself form a clique of size at most two. Add a point adjacent to all five. Its link is triangle-free and every old ambient top contains a cycle edge, forming a triangle with the new point.

Recompute markings on this new host. No old ambient bare edge has become marked in either construction. Its safe sets on old points are therefore ambient-safe, and adjoining the new point to an old top is impossible. The host is $K_4$-free of safe rank at most $a$. Applying smaller-cap comparison here and on the reduced $V$ gives
$$
 M(2a-1)\ \ge\ M(a)+M(a-1)+a\ \ge\ (u+1)+(v-3)+a .
$$
Again this covers $u+v+a-2$. Take an induced restriction of the constructed comparison to that order and relabel arbitrarily.

**Stronger version with no list.** At $a\ge4$ use (B+) with $p=q=a-1$ and $j=1$. It gives $M(2a-1)\ge2M(a-1)+a+4$. Thus $t_U+t_V\le6$ alone suffices, irrespective of the structure of the crossings. The smaller $a$ here give full cap at most five, covered by the same signing lemma. The corresponding unequal-rank bound and the resulting separator condition are in the [main note](README.md).

## 5. Scope and verification

The proof is on paper. It uses the matching principle of Xu, Xie and Radziszowski as presented in [Live §1](../../Traces/Live.md), with the extra sites and controlled mate choices proved above. No Ramsey table, solver, signing of a large input, or unproved gap statement enters the proof. For $p=1$ the matching is empty. The restriction $q\ge3$ in (B) matters for choosing the edge in §1. No priority claim or formal kernel verification is made.

### Reproduction

[check_balanced.py](check_balanced.py) builds ten fixed examples from its own input definitions. The first blocks are an edge, a five-cycle and the eight-cycle with all antipodal chords. The second blocks are that eight-vertex graph with the four-cycle choice, and the graph obtained from $K_4$ by subdividing each edge twice with the common-centre choice. Nonempty matchings use both indicated orders of the second anchor list. These are controls of the construction and need not be Ramsey extremizers.

The checker enumerates independent sets directly by first selected vertex, independently of the charge table. It checks the actual assembled graphs for triangles, order and rank, checks the set of site masks, and restores every independent set into the original two graphs, checking both independences and the size. A redirect counts use of the special refill rule, per matched vertex. The ten runs cover 252,495 independent sets and 1,472 redirects. These positive finite controls are separate from the proof for all graphs. The six-site pattern was found by exploring small row and edge assignments. No characterization of failed searches or negative search result is used.

From the repository root, with Bash, GNU timeout and standard-library Python (tested on 3.12.16), use 30 CPU seconds, 256 MiB of virtual memory and 60 seconds of wall time.

```bash
(
  ulimit -t 30
  ulimit -v 262144
  unset PYTHONOPTIMIZE
  timeout 60 python3 -B RamseyRelative/Parallel/39-separator/check_balanced.py
)
```

Expected output

```text
1+3  n=12  alpha= 4  masks=17  sets=   127  redirects=   0
1+7  n=20  alpha= 8  masks=17  sets=  7224  redirects=   0
2+3  n=16  alpha= 5  masks=17  sets=   491  redirects=   2
2+3  n=16  alpha= 5  masks=17  sets=   491  redirects=   2
2+7  n=24  alpha= 9  masks=17  sets= 28307  redirects=  94
2+7  n=24  alpha= 9  masks=17  sets= 28841  redirects=  94
3+3  n=20  alpha= 6  masks=17  sets=  1561  redirects=  16
3+3  n=20  alpha= 6  masks=17  sets=  1553  redirects=  12
3+7  n=28  alpha=10  masks=17  sets= 91920  redirects= 720
3+7  n=28  alpha=10  masks=17  sets= 91980  redirects= 532
```
