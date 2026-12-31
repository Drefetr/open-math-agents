# Blocking contacts in one selection

**Theorem.** Let $P$ be an independent pool of size $p$ in a graph of safe rank $C$. In **any one** safe selection $T$ disjoint from $P$, write $h=C-|T|$. There are original forbidden cliques for at least $p-h$ distinct labels in $P$, using only those labels and points of $T$. They can be partitioned into **three matchings**. Two suffice unless a triangle-free graph on the selected points contains a connected edge-critical subgraph with odd vertex cover number and minimum degree at least three.

At first-failure order a second application gives **one matching** covering $p-d+1$ labels from at most six intrinsic $(C-d+1)$-selections, with a deletion bill linear in $p$, even when $C$ is much larger. One may take $d=o(p)$. This replaces the logarithmic selection count in [Rainbow contacts](RainbowContacts.md) at a larger constant in the bill. Supporting tips may be shared within one selection.

## 1. Records and covers

In the original four-clique-free graph a forbidden clique is a bare edge or a triangle. Give a label $i\in P$ a record $e-\{i\}$ whenever $i\in e\subseteq T+i$ for such a clique $e$. A record is a singleton or an edge of the triangle-free graph on $T$. For $A\subseteq P$ let $F_A$ be the multigraph of all those records for labels in $A$, with a fresh private leaf appended to each singleton. Parallel edges retain separate labels. Write $\tau$ for vertex cover number and $\nu$ for matching number. Padding preserves both numbers, since a leaf in a cover may be replaced by its neighbour.

We have
$$
                      \tau(F_A)\ge |A|-h .                       \tag{1}
$$
Indeed deleting a cover in $T$ permits all of $A$ to return. Every mixed conflict has exactly one label. The proof works with any upper bound on safe rank, keeping the original witnesses frozen. If $T$ is safe after a physical deletion of the pool and other points, every record of size two has a supporting tip outside $T$ surviving that deletion.

## 2. A matching lemma for several lists

Use any number of boards, each a multigraph of labelled edges as above, with disjoint vertex sets. For board $j$ restrict to labels in $A$, obtaining $F_{j,A}$. Define
$$
 b_j(A)=\max\{\lceil\tau(F_{j,A})/3\rceil,\ \lceil\nu(F_{j,A})/2\rceil\}.
$$
One may also include $\lceil\tau(F_{j,A})/2\rceil$ in the maximum if the underlying simple graph has no connected subgraph of minimum degree at least three with odd vertex cover number for which removing any edge lowers that number. Then some matching with distinct labels has size at least
$$
             \min_{A\subseteq P}\left(p-|A|+\sum_j b_j(A)\right). \tag{2}
$$

Here are details of the topological input. We use the deficiency form of topological Hall and the ordinary-graph matching-complex lemma from [V. Jandhyala, sections 4.2?4.4, Lemmas 4.1?4.3](https://hexagonmath.org/pdf/2612.03499v1#page=9). We give the argument to make the parameters, parallel edges and coefficient field explicit. For background on the matching-number bound see [Haxell, Narins and Szab?](https://arxiv.org/abs/1401.0169).

Write $P_k$ for vanishing reduced homology over $\mathbb F_2$ in degrees $-1$ through $k-2$. This is vacuous for $k\le0$. A cone has every $P_k$. We use three elementary rules.

* Adjoining a vertex over a link with $P_{k-1}$ preserves $P_k$. In a cycle separate the terms containing that vertex, fill their coefficient cycle in the link, and subtract the boundary of its cone. The remainder bounds in the old complex.
* Forbidding a pair in a complex with $P_k$ preserves $P_k$ if its common link has $P_{k-1}$. Fill a cycle in the old complex. The coefficient of the pair in this filling is a cycle in the common link since the boundary avoids the pair. Fill that coefficient and add the boundary of its join with the pair to cancel all occurrences.
* Joins add the indices. The augmented chains graded by face size are tensor products, so this follows by the field K?nneth formula.

For the first two bounds on one board allow an arbitrary subgraph of the line graph on all record occurrences, retaining its vertices but relaxing some clashes. Its independence complex has $P_k$ for $k=\lceil\tau/3\rceil$ and for $k=\lceil\nu/2\rceil$. Prove the assertions separately by induction on the number of remaining clashes. With no records $k=0$. An isolated occurrence gives a cone. Otherwise pick a clash involving a member of a maximum matching of records. Relax this clash, then use the pair rule to restore it. Its common link in the relaxed complex is given by discarding both occurrences and their remaining clash neighbours. All discarded records meet the at most three board vertices of the clashing pair. Thus the residual cover number drops by at most three. At most two members of the chosen matching disappear, because one of the pair is itself a matching member and the other meets it. Both inductive thresholds suffice.

For the extra bound put $k=\lceil\tau/2\rceil$ and use the full matching complex. The following is the edge-critical argument of Jandhyala's Lemma 4.2. Induct on the edge count and then the number of incident edge pairs. For an edge $uv$, the link after removal has board the graph without $u,v$ and loses at most two cover units. Thus the vertex rule suffices whenever deleting the edge leaves cover number at least $2k-1$. This covers parallel edges, even positive cover number and all noncritical cases. In the remaining odd critical case an isolated edge gives a cone. A leaf cannot occur in a larger component, since after deleting another edge at its neighbour a minimum cover may use the neighbour instead of the leaf and hence still cover the deleted edge. There must be a degree-two vertex, since otherwise a component of odd cover number violates the hypothesis, ignoring isolated vertices. Split it into two leaves. The cover number cannot fall, no forbidden subgraph is created, and incidence decreases. Forbid simultaneous use of the two split edges to recover the old complex. Their common link discards the old degree-two vertex and its two neighbours, losing at most two cover units since the two neighbours cover all removed edges. The pair rule finishes.

For each $A$ the matching complex restricted to these colours is the join of the board complexes, giving $P_{\sum b_j(A)}$. Let $s$ be the right side of (2). Add $p-s$ dummy slots, each a discrete complex offering one vertex per colour, and take the join. Each nonempty set of colours $A$ now has $P_{|A|}$ on restriction. To see the full-colour conclusion directly, start with the empty face. Recursively on nonempty $A$ fill the sum of the chains already constructed for $A-i$, $i\in A$, using colours in $A$. This sum is a cycle by double cancellation and has degree $|A|-2$. Mapping a face to its colours, or zero for a repetition, commutes with boundary over $\mathbb F_2$. The filling therefore projects to the face $A$ by induction, as only that face has full dimension there and its augmented boundary is nonzero. The final chain contains a face using every colour. Removing dummy vertices costs at most $p-s$, proving (2).

## 3. One selection

Use three disjoint copies of $F_P$ as boards. For every $A$ their indices sum to at least $\tau(F_A)$, so (1) and (2) give $p-h$. Forget the copy indices but keep the three groups. This proves the theorem, including the two-group version by using two copies with the extra bound. The possible critical subgraph lies among the actual selected points since private leaves cannot participate. In particular two groups suffice for any 2-degenerate record graph, or for a bipartite one by matching and cover duality.

There is a quantitative version. For each $F=F_A$ we may increase its index in (2) to include
$$
             \max_{Z:\ F-Z\ {\rm ordinary}} \lceil\tau(F-Z)/2\rceil,
$$
where ordinary means free of the critical subgraphs above. Indeed induct on the number of edges incident to $Z$. With none the ordinary bound applies. Delete one such edge and then restore it by the vertex rule. The deletion leaves $F-Z$ unchanged. The link removes the two endpoints, so for the remaining deletion set its ordinary graph is a subgraph of $F-Z$ losing at most two cover units. The link has the required index by the same induction.

If two groups miss at least $h+r$ labels even optimally, for $r>0$, some $A$ has
$$
                 \tau(F_A)-2 b_1(A)\ge r .
$$
Indeed the minimum in (2) with the improved indices is then at most $p-h-r$. Use (1) at a minimizing $A$. On this same board $\tau(F_A)\ge 3r$ by the first term in $b_1$, and **every vertex set meeting all critical obstructions has size at least $r$**, since deleting it loses at most its size in cover number. This uses only the record graph for the offending labels.

## 4. Keeping the number of actual selections bounded

In one least failure of order $M(C)+1$, fix an exterior deletion $Y$ and $1\le d\le p$. Write $m=p-d+1$, $L=C-d+1$. Suppose
$$
              p+|Y|+5\min\{3m,L\}\le\Delta_d(C).                \tag{3}
$$
Make six boards successively. Delete $P,Y$ and all earlier reservations. By smaller-cap comparison the remaining graph has an intrinsic $L$-selection. On that selection apply section 3, retaining just $m$ distinctly labelled records in three groups. Reserve either all $L$ selected points, or all retained endpoints and one surviving tip per pair, whichever bill in (3) is used. In the first case endpoints of different boards are disjoint, but tips need not be. In the second case all used exterior resources are disjoint across boards. Within one board tips may coincide. If disjointness of resources across boards is required, use $3m$ without the minimum in (3).

For any $A$, each trimmed board retains at least $|A|-(d-1)$ occurrences from $A$. One of the three groups contains at least a third of these, hence its matching number on $A$ is at least $(|A|-d+1)/3$. The six matching-number terms in (2) thus sum to at least $|A|-d+1$. We get a single matching with $m$ distinct labels. The selected ends on each board coexist inside its actual intrinsic selection. The proof uses the matching on each restricted board, which may depend on $A$. Taking a largest group just once would lose this property.

With the bill $p+|Y|+2L\le\Delta_d(C)$ one can instead use three full boards directly by (1) and (2). With $|Y|=O(p)$, the linear bill $p+|Y|+15m$ permits $d=o(p)$ uniformly for $C\ge p$ by [the growth argument](RainbowContacts.md#scale-without-a-ramsey-table). No individual jump monotonicity is used.

## 5. Paying for distinct supporting tips

There is a separate dichotomy on the **same** $T$, now assumed intrinsically safe in $H=G-(P\cup Y)$, where $Y$ is an arbitrary exterior deletion. Keep the singleton records. For a pair $xy$ replace it by every triple $xyz$ with $z$ a tip of $xy$ in $H$. Every such $z$ lies outside $T$. Require disjointness of these enlarged records within each group.

Suppose five groups can serve at most $p-h-r$ labels for some $r>0$. Then there exists a nonempty $Z\subseteq V(H)-T$ with
$$
     |Z|\le p-h-r,\qquad
     s_{H-Z}(T)\le |T|-|Z|-r,                                   \tag{4}
$$
where the rank on $T$ uses witnesses anywhere in $H-Z$. In particular every intrinsic selection of size at least $|T|$ in $H-Z$ must bring in at least $|Z|+r$ new vertices. This persists under all further deletions.

**Proof.** Let $u(A)$ be the transversal number of the enlarged records of labels in $A$. The clash argument of section 2 gives $P_{\lceil u(A)/5\rceil}$ since two intersecting records now use at most five points. Apply the colour argument to five copies. Some $A$ satisfies
$$
                    u(A)\le 5\lceil u(A)/5\rceil\le |A|-h-r .
$$
Split a minimum cover as $B\subseteq T$ and $Z$ outside $T$. On $T-B$ no singleton of these labels survives and $Z$ contains **every** tip in $H$ of each remaining record pair. The pair graph there has cover number at least
$$
                     |A|-h-|B|\ge |Z|+r
$$
by (1). In particular there are pairs and $Z$ is nonempty. The pairs are all bare in $H-Z$, proving (4). This counts the real cost of losing all supports even if the pairs overlap.

**Order consequence.** Fix $|T|=C-d+1$ and $m=p-d+1>r$. For any integer $q\ge1$ such that
$$
                      p+|Y|+q(m-r)\le\Delta_d(C),
$$
either one of the selections after at most $q-1$ such steps serves more than $m-r$ labels in five groups with tips, or there are $q+1$ selections of this size in successively smaller induced graphs. For every $i<j$ they satisfy
$$
                       |T_j-T_i|\ge |Z_i|+r .
$$
Indeed apply (4) and delete $Z_i$ permanently before using the order bound again. Thus in the second case the selections are pairwise separated. They cannot be repeats of one fixed maximum. This branch alone yields no contradiction.

## 6. A sharp two-group control

Take a path $1,2,3,4$. Join each of two independent points $a,z$ to the entire path, another $b$ only to $2,3$, and a leaf $w$ only to $z$. Put $P=\{a,b\}$, $T=\{1,2,3,4,w\}$. This graph is four-clique-free. The set $T$ is intrinsically safe after deleting $P$, with all path edges supported by $z$. The rank is five. With $z$ selected one loses $w$ and at least two path vertices. Without $z$, taking both labels requires losing two path vertices, and taking one requires losing at least one.

On this maximum the only record for $b$ is $23$, meeting every record for $a$. Thus one matching can serve just one label. Two groups suffice. Disjoint copies give equality in the half-size guarantee for a single matching in the two-group case at every scale. The graph is below first-failure order. It does not separate two groups from three.

For the tip distinction take $n$ disjoint copies of the path and its two labels, sharing just one $z$ and one $w$. The same rank argument gives $4n+1$, with all path points and $w$ selected after deleting the labels. Every pair needs the same tip $z$ there, so five groups with tips can serve at most five labels, even though two groups without tip reservations serve all $2n$. Deleting $z$ makes the selected paths bare and costs exactly $2n$ selected points. This illustrates (4) below Ramsey order.

[Checks](selection_layers.py) verify the control and the list and reservation arguments. It remains open whether two groups always suffice and whether Ramsey order forces a full matching on a single suitable selection.
