# Simultaneous exterior losses on a joint witness

**Result.** There is an exact rank loss for protecting an entire exterior set against one joint witness. Substituting it into the smaller-cap comparison improves the neighbourhood bound of [Joint witnesses](JointWitnesses.md). Counting just singleton obstructions already gives a global order inequality. If a point misses the fixed part of the witness, it needs an insoluble choice among doubled triangle contacts. All flexible bare pairs disappear from this particular test. A family with arbitrarily many common exterior points attains the sharper loss.

## 1. One witness with two kinds of choices

Use the [same fixed system](JointWitnesses.md#1-a-common-relaxation-with-an-exact-comparison-target) $\mathcal H$ of all bare pairs and retained triangles in a four-clique-free $G$. It has rank $C$ and $n=M(C)+1$ in a first failure. The arguments also allow the original unthinned constraints. We only need the first-failure hypotheses for inequalities invoking Ramsey order. Write $s$ for independence number in the restricted system.

Allow a joint witness $W$ to contain $b$ bare pairs and $q$ retained triangles, all vertex-disjoint, with **no other constraints** in $W$ and $|W|=C+b+q$. Call the pairs and triangles blocks and write $K$ for the remaining $C-b-2q$ points of $W$. Any choice omitting one point per block gives a top. Such witnesses include all those of the preceding note with $b=0$. The gain proof there applies unchanged to a family of constraints of either size, without any claim that each bare pair has a private witness.

For $X\subseteq W$ put
$$
 r(X)=|X|-\#\{\text{blocks meeting }X\}.
$$
This is monotone. It counts the rank spent by discarding $X$ before making the free omissions in the untouched blocks.

## 2. The common loss formula

Let $A\subseteq V-W$ be arbitrary, with no safety requirement. For each constraint in $W\cup A$ meeting both sides, record its intersection with $W$. These records have one or two points. Define
$$
 \lambda(A)=\min_{X\text{ hitting all records}} r(X).
$$
Then
$$
 \begin{split}
 C-\lambda(A)&=\max\{|T|:T\subseteq W,\ T\text{ independent in }\mathcal H,
                    \text{ no mixed constraint in }T\cup A\},\\
 s(A)&\le\lambda(A),\qquad
 |A|\le M(\lambda(A))\quad\text{if }\lambda(A)<C.                 \tag{1}
 \end{split}
$$
Indeed discard a hitting set and one point in each untouched block. Conversely the complement in $W$ of any feasible $T$ hits every record and every block, and has price exactly $C-|T|$. Now the same $T$ works with **every** independent subset of $A$. Take a largest such subset and then apply smaller-cap comparison to $G[A]$. The rank formula is exact even when the Ramsey inequality has slack.

Using all of $N_G(A)\cap W$ as the hitting set recovers the earlier bound. Formula (1) can keep contacted points. The minimum must hit records arising from two exterior points together, including points that need not occur together in any one preselected exterior top. For any fixed integer $t<C$, the largest exterior order protected at cost at most $t$ is equivalently the maximum, over $X$ with $r(X)\le t$, of the following independence number. Delete exterior vertices forming a bare pair or a retained triangle with $W-X$ alone, then join remaining exterior pairs having a retained triangle with a point of $W-X$. An independent set in this auxiliary graph has all its mixed records hit by $X$, and conversely. No internal constraint of $A$ goes into this auxiliary graph.

## 3. The exact singleton obstruction

For $z$ outside $W$, zero loss would give an independent set of size $C+1$. First test for a bare contact to $K$ or a retained triangle with two points of $K$. Either already blocks zero loss. Otherwise apply the following rule.

* In each bare block at most one point sees $z$, since the block edge is bare. Omit that neighbour if present.
* In a triangle block at most two points see $z$ by four-clique-freeness. With at most one, omit that neighbour if present. With two, call the block doubled. Neither contact is bare, since the two neighbours are adjacent.
* In each doubled block keep its nonneighbour and choose exactly one of its two neighbours to keep. This restriction loses nothing for testing zero loss. Any choice keeping both neighbours can replace one with the nonneighbour without creating a mixed constraint or a new internal constraint.

On the $2d$ neighbours from the $d$ doubled blocks form a graph $L_z$ consisting of the $d$ pair edges and the pairs forming retained triangles with $z$. Exclude a position if it forms a retained triangle with $z$ and a point in $K$. Then zero loss is equivalent to an independent choice of one nonexcluded position per pair. These are precisely the remaining constraints, so the test is a two-clause Boolean formula. Importantly $L_z$ is a subgraph of $G[N_G(z)]$ and hence triangle-free.

If $z$ misses $K$, there are no exclusions. Thus
$$
                    \alpha(L_z)<d,\qquad 2d\le M(d-1)              \tag{2}
$$
for $d>0$, and $d=0$ is impossible. In particular $d\ge4$ by $M(0)=0,M(1)=2,M(2)=5$. This conclusion applies even if $z$ has contacts to arbitrarily many bare blocks. More generally an independent set of positions in the graph after exclusions saves one point per represented pair. Keeping just the nonneighbour in each unrepresented doubled block costs one extra omission there.

## 4. A global Ramsey order test

For each exterior point write $a_z$ for its number of neighbours in $K$, $b_z$ for the bare ones among these, and $d_z$ for the number of doubled blocks. Then
$$
                       2a_z+2b_z+d_z\ge4.                         \tag{3}
$$
Only $a_z=1,b_z=0$ remains after (2) and the immediate cases. With no doubled pair the choice works. With just one doubled pair the single core neighbour cannot exclude both positions, since that would form a four-clique with them and $z$. Thus at least two doubled pairs are needed in this case.

Write $D$ for the union of the triangle blocks, and $\deg_O,\deg_{B,O}$ for degrees to the exterior in $G$ and the bare graph. Summing (3), counting two incidences per double, gives
$$
 n-C-b-q\le
 \frac12\sum_{x\in K}(\deg_O(x)+\deg_{B,O}(x))
 +\frac18\sum_{x\in D}\deg_O(x)
 \le (C-b-2q)\frac{C+\beta}{2}+\frac{3q(C-2)}8,                    \tag{4}
$$
where $\beta$ is maximum bare degree. Indeed every neighbourhood is safe, hence has order at most $C$, and every triangle point already sees its two partners. No contact to a flexible bare pair is charged.

This can be applied to every joint witness at once. For example let $L=(C+\beta)/2$. Rearranging gives a restriction on the two kinds of simultaneous gain,
$$
                 b(L-1)+q(2L-1-3(C-2)/8)\le C(L+1)-M(C)-1.
$$
It does not prove the existence of a family exceeding this budget.

## 5. A common exterior class and sharpness

Suppose $A$ is a nonempty exterior set, each of whose members sees exactly the same set $U$ in $W$, consisting of two points in each of $d>0$ triangle blocks and no others. Independence is then automatic since a common adjacent pair precludes edges in $A$. On $U$ take the graph $L_A$ of the $d$ pair edges plus all pairs forming a retained triangle with **some** member of $A$. This graph is triangle-free since any one member sees all of $U$. Then
$$
              |A|\le\lambda(A)=d-\alpha(L_A).                    \tag{5}
$$
For the exact loss, keep all the nonneighbours in the touched blocks, as replacing a second neighbour costs nothing. Keep a maximum independent set in $L_A$ as well. Conversely one may normalize any optimum this way, and the retained positions must be independent. There are no bare contacts or two-exterior records here. In particular the old neighbourhood price $d$ can be reduced by the full independence number. The union of the records matters. For example in the construction below take two disjoint copies of the eight-cycle with opposite chords and two added vertices. In the relaxation keep the private triangles, and for each added vertex keep the triangles through the edges of its own copy alone. The two separate systems each have rank eight by (6). The combined rank is sixteen, the loss for either added vertex is one and their common loss is two. This example uses a relaxation without a minimality requirement.

**Sharp family.** Take any triangle-free graph $F$ on $2d$ vertices with a specified perfect matching and $\alpha(F)<d$. Complete each matched edge to a triangle by adding a private third point adjacent only to its ends. Add $t\ge1$ independent vertices adjacent exactly to the $2d$ old vertices. The graph is four-clique-free. All edges are supported, and its only triangles are the private ones and the triples through the added independent vertices and edges of $F$. With the full original constraints the rank is exactly
$$
                         \max\{2d,\ t+d+\alpha(F)\}.              \tag{6}
$$
Without the added vertices take the private thirds and one end per matched edge. With any added vertex the old selection must be independent in $F$, after which all private thirds and all added vertices can be taken. Thus $t=d-\alpha(F)$ attains (5) with the private triangles as a joint witness. One further vertex increases the cap. Disjoint copies of the eight-cycle with opposite chords give unbounded equality examples, since its only independent fours on the cycle alone are the two alternating sets and both use chords. These controls are below first-failure order by disjoint edges alone, since $3d+t<4d$.

[Checks](exterior_losses.py) compare (1) with direct maximization, the singleton rule with actual returns, and (6) with direct ranks. These are local checks of paper proofs. The unresolved step is to force enough simultaneous gain or a low enough common loss at first-failure order. No unrestricted decoding theorem follows.
