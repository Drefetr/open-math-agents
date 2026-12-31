# Paying for a deletion with matched template sites

[ContactExpansion](ContactExpansion.md) left dense edges between two sets as an obstruction. At the basic coverage threshold we can now remove one entire class of traces for a bill of $b$ and recover **$b$ additional vertices on top of a full Ramsey template**. The density between the two sets can be one. The construction needs blockers on the surviving set from enough outside vertices. When that set is close to maximum, Ramsey order supplies them.

## 1. The finite construction

Let $H$ be four-clique-free of safe rank at most $C$, using its own bare edges and triangles. Write $d(T)=C-|T|$. Let $Q$ be triangle-free on $m$ sites with independence number $b$. Take distinct independent sites $y_1,\ldots,y_p$, $p\le b$, and distinct independent vertices $x_1,\ldots,x_p$ of $H$, forming $X$. Take $B\subseteq V(H)-X$ and assume
$$
      |B-T|\le d(T) \qquad\text{for every safe }T\text{ with }d(T)<b. \tag{1}
$$
As before it suffices to test inclusion-maximal selections.

For each $x_i$ choose a blocker $D_i$ in $B$, a bare neighbour singleton or the other two points of a triangle through $x_i$. Require the $D_i$ to be pairwise disjoint. In $B_0=B-N_H(X)$ assign a row $R_v$ to each site $v$ of $Q$ satisfying

* each row is independent in $H$, and adjacent sites have disjoint rows;
* for every independent $J\subseteq V(Q)$ the union of its rows has size at least $|J|$.

These are the [row requirements](ContactExpansion.md#deterministic-part) at slope one and zero additive allowance. The rows avoid every $D_i$.

**Result.** There is a four-clique-free graph of safe cap at most $C$ and order $|H|+m+p$.

Keep $H,Q$ and the contacts from sites to their rows. Add each $x_i y_i$. Add independent new vertices $z_i$ with neighbourhoods exactly
$$
                          N_H(x_i)\ \cup\ N_Q(y_i).
$$
This uses the [distance gluing](DistanceRecovery.md#2-one-operation-in-an-arbitrary-host) idea, with a different decoding because the rows already join the two graphs.

**Triangles.** Before the $z_i$ are added, the only triangles lie in $H$. Indeed the full contact row of $y_i$ includes $x_i$ and is still independent, and adjacent full rows remain disjoint. Within the neighbourhood of $z_i$ the template part is independent, and it has no edges to $N_H(x_i)$. Row contacts avoid that neighbourhood and the matched contacts cannot cross it because $X$ is independent. The only edges there lie in $N_H(x_i)$, which is triangle-free, and already have tip $x_i$. Thus no four-clique occurs. All old bare edges stay bare. All template edges, row contacts, matched contacts and edges from $z_i$ to $N_Q(y_i)$ are bare. For a bare $x_i u$ in $H$, $z_i u$ is bare too.

**Decoding.** Given a safe output selection, start with its old part in $H$ and its selected sites in $Q$. For every selected $z_i$,

* if $x_i$ is absent, add $x_i$ to the old part;
* otherwise count $y_i$ as an additional site.

Call the resulting sets $T,J$. The first operation is safe in $H$ because a bare obstruction would block $z_i$ and a triangle obstruction would form a triangle with $z_i$. Independence of $X$ makes the restorations simultaneous. In the second operation $y_i$ was absent by the bare matched contact and none of its neighbours was selected by the bare edges at $z_i$. The additional sites are mutually independent. Thus $J$ is independent and the original selection has size $|T|+|J|$.

If $|J|>d(T)$ then (1) applies. The rows of the actually selected sites avoid $T$, even after restoration since they avoid $X$. They account for at least one distinct omission per actual site in aggregate. Each additional site has $x_i\in T$, so $T$ misses a point of $D_i$. These charges are disjoint from each other and from the rows. Hence $|B-T|\ge |J|$, impossible. The additional sites need not satisfy their own row constraints after decoding.

## 2. Removing one of two sets at the tight opening

In $G$ delete $k$ points to obtain $H_0$. Suppose every intrinsically safe $T$ in $H_0$ of deficit $d<b$ satisfies
$$
                   |A-T|\le d \quad\text{or}\quad |B-T|\le d .      \tag{2}
$$
Let $|A|\ge b$. Delete any $b$ points $Z$ of $A$ to obtain $H$. Intrinsic safety survives upwards from $H$ to $H_0$, so the first option is now impossible. The set $B-Z$ satisfies (1) in $H$. A blocker from $H_0$ whose points all survive is still a blocker in $H$.

For a template of order $M(b)$ the net change from $G$ is
$$
                       M(b)-k-(b-p).                              \tag{3}
$$
In particular at $k=M(b)-1$ all $b$ matched sites suffice. If $|A\cap B|\ge b$, simply delete $b$ common points. This eliminates both classes and disjoint union with the template suffices. The case of interest has small overlap and arbitrarily dense crossing edges.

### Supplying the matched vertices

Take $G$ of maximum order at the least failing cap, $k\le C$, and $b$ least with $M(b)>k$. Thus $b=O(\sqrt{C\log C})$. Assume $|A|,|B|\ge c C/\log^2 C$ for fixed $c>0$, and each induces a triangle-free graph. Call a vertex outside $B$ active on $B$ if it has a blocker there in $H_0$. For all sufficiently large $C$, (2) forces
$$
       \boxed{\quad\text{each of } A,B\text{ has at most }8b(C+1)
                         \text{ active outside vertices in }H_0.\quad}       \tag{4}
$$

Indeed if $B$ exceeds this count, at most $b(C+1)$ candidates are deleted or lose their chosen blocker to $Z$. Set $B'=B-Z$. At most $2bC$ points see more than $|B'|/(2b)$ points of $B'$ by the degree bound $C$ and double counting. Greedily pick $b$ remaining candidates. Each costs at most $3(C+1)$ exclusions for its closed neighbourhood and neighbours of its two or fewer chosen blocker points. Thus $X$ is independent, the blockers are disjoint, and $B_0=B'-N_H(X)$ retains at least half of $B'$.

On this one triangle-free set use [ContactExpansion, Section 3](ContactExpansion.md#3-applying-the-recovery-at-maximum-order) with $h=0,\ell=1$. Explicitly, if the internal maximum degree is at least $|B_0|/(64r)$ for $r=40$, restrict to a largest open neighbourhood, which is independent. Otherwise keep $B_0$. The self-edge term in the contact cost is at most $1/64$ and the equality term is $o(1)$ since $\Delta(Q)\le b$. The expansion sum tends to zero as there, with $m=M(b)=O(C)$ by Ramsey growth. This supplies the rows, with no dependence on edges from $A$ to $B$. Now (3) is positive. Interchange the two sets for the other bound.

**Unconditional exclusion for large cores.** If either set, say $B$, is itself intrinsically safe in $H_0$ and $C-|B|=o(C/\log C)$, its inactive outside vertices have independence number at most $C-|B|$. Any independent group of them joins $B$. Hence their number is at most $(C+1)(C-|B|)$ by greedy colouring. At Ramsey order this leaves $\Omega(C^2/\log C)$ active vertices, contradicting (4). The same argument works with original safety and original blockers since these blockers persist on their surviving points. In particular **any two prescribed safe near-maxima in this range admit one inclusion-maximal intrinsic selection of deficit $d<b$ missing more than $d$ points from each**, regardless of the edge density between them.

For smaller sets, (4) leaves a common exterior missing at most $k+|A|+|B|+16b(C+1)$ vertices of $G$, each surviving point individually compatible with each set when both are safe in $H_0$. This is a restriction on individual compatibility only.

## 3. A separation at the same opening and depth

Let $m=M(b)$, $k=m-1$, $s=k+b$ and choose $C\ge 4s+2b+4$. Take independent banks $L,R$ of order $C$. Mark out disjoint two-point parts $L_i,R_i$ for $1\le i\le s$. Put in all bank crossings except $L_i\times R_i$ for equal indices. Add $s$ independent vertices $x_i$ seeing just $L_i\cup R_i$. The graph is triangle-free. Its independence number is $C$. A selection using one bank loses two points per extra vertex, while a selection using both banks uses at most four bank points and at most $s$ extra vertices.

Open the first $k$ extra vertices. Use as left core the points outside all parts, and as right core all points except one from each of the last $b$ parts. These cores satisfy (2). A trace of deficit below $b$ uses only one bank, and every selected extra vertex costs it a distinct omitted point outside that bank's core. Every crossing between the cores is present and bare. In particular no one independent row can hit both entire banks through these cores.

Delete $b$ points of the left bank outside the parts. The last $b$ extra vertices now serve as $X$ with distinct bare blockers on the right core. There are at least $m$ untouched points outside the right parts, so use distinct singleton rows. This gives an order gain of one. At the same opening a pure deletion to deficit $b$ must remove at least $b$ points from each intact bank. Even adding $M(b)$ points then gives change at most $1-2b$. This comparison concerns that opening and depth only. The control is below Ramsey order.

The general covering problem remains open. In particular the result does not assert that two sets cover the traces, and the extra $b$ points do not fund arbitrarily many such deletions. [Checks](matched_contacts.py) recompute the output conflicts and exercise both decoding branches. These are paper proofs.
