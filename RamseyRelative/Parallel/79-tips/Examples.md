# What the records can and cannot detect

These are controls below first-failure order, or local examples without the first-failure hypotheses. They make no numerical claim about a counterexample. The statements using the two selector constructions are symbolic, for arbitrary permitted sizes.

## 1. A genuine hit can miss an intrinsic set

On $0,\ldots,7$ take edges

~~~text
01 02 03 04 12 13 15 24 25 36 37 47 56
~~~

The triangles are $012,013,024,125$. The bare pairs give the path $4,7,3,6,5$, with unique independent triple $345$. A bare-free five-set either contains $012$ or uses two of $012$ with $345$. The latter choice forces $013,024$ or $125$. Thus the cap is four, attained for instance by $1267$. There is no $K_4$.

On $01$ the raw records are $\{2\}$ and $\{3\}$, realized by $01267$ and $01345$. Only the first is genuine. Deleting $0,1,2$ leaves both residual link graphs edgeless. There are no endpoint bare contacts. Yet $345$ survives intrinsically and returns the missed set $01345$. This example alone has two thin spokes on $013$.

**One thin spoke, rigidity and criticality.** The failure of that step persists under stronger local hypotheses. Use an edge-minimal unsignable $K_4$-free graph without isolates and its independent blow-ups as in [61, Obstruction §4][o61]. Every edge is thick and a partial signing splitting every touched triangle must be empty, by minimality and restriction to representatives. Start with just the book $012,013$. Glue a separate such blow-up to each of $02,12,13$ along that edge, with fresh interiors. Give each class at least two clones. In the copy at $13$ give the class of $3$ more vertices than all other classes of that copy together.

All triangles outside the book lie in individual copies, and the gluing preserves $K_4$-freeness. Only $03$ is thin. A partial signing vanishes on each copy, then on $01$ by $012$, then on $03$ by $013$.

Apply the pentagons and compatible-demand tree of [61 §2][o61] with its distinguished set **empty**. Demands are all core triangles. Triangles sharing a vertex are compatible, since the remaining points are in its triangle-free neighbourhood. They form a connected intersection graph because the core is connected and every edge is in a triangle. With $p$ core vertices and $r$ leaves the cap is $2p+r-1$ by the same slot count. Each demanded triangle has a bare-free candidate of size one larger with only that triangle's edges. The four bare-criticality arguments of §2 use just the pentagons and compatible leaves, so all apply here. For erasing $01$ take the candidate at $012$, for $03$ use $013$, and for any copy edge use a triangle inside its copy. In each case the other two edges remain marked. Thus every edge is critical.

On erasing $01$, every witness contains $2$ and misses $3$, since $03$ turns bare. Delete $0,1,2$ and the original bare contacts at the endpoints. In the link at $0$, point $3$ is isolated on this domain. In the link at $1$, the clones of $3$, including $3$ itself, are independent twins with all remaining link neighbours in their copy. All corresponding edges are thick. A maximum independent set must contain the whole class, since otherwise one could remove its neighbours and take the class, gaining size. Thus all minimum residual covers on both sides avoid $3$. The candidate for $013$ minus $0,1$ contains just $3$ from the core. Its other points are fillers missing the endpoint bare contacts and outside the links. It is independent and survives every such choice of covers. Hence even these local restrictions do not justify discarding the nongenuine record.

**Singleton versus all compulsory.** A different example on $0,\ldots,8$ has edges

~~~text
01 02 03 12 13 34 05 25 35 57 16 26 36 68
~~~

On $0,\ldots,4$ the book with bare $34$ has cap three. The two pendant pairs $57,68$ contribute at most two, attained with $7,8$. The old markings on the first five labels are unchanged. A bare-free six-set whose only triangles use $01$ must take four of the first five vertices. It contains $0,1,2$ and one of $3,4$. Both choices work with $7,8$, and all four spokes at the two tips are thick. Thus both families are exactly $\{\{2\},\{2,3\}\}$.

## 2. A strict gain over deleting all tips

Take the complete tripartite graph with parts $X,Y,Z$ of sizes $2,2,k$, $k\ge3$. Put $S=X\cup Y$. The graph is $K_4$-free, all edges are marked, and the cap $C=k+2$ is the sum of the two largest parts. Every joint record consists of $k-1$ tips, and every such subset occurs. Each recorded set has triangles on all four edges of $S$. Two arbitrary tips hit the records. For each $s\in S$, $D_s=K_{2,k}$ has cover number two and loses both units after deleting $S$ and those two tips.

The actual remainder is independent of size $k-2=C-4$. Thus the rank drop costs six points, attaining the first-line deletion count of [the report, (3)](README.md) and giving a right side of five there. The all-tip test of [37 §6][r37] deletes $4+k$ points with empty remaining hypergraph, a right side of $3+k$. The improvement is exactly $k-2$ and holds without a single-edge criticality assumption. The comparison here concerns **return costs**. These small graphs lie below first-failure order.

## 3. Joint records in rigid marked graphs

For clarity we describe the part of [37, Obstruction §§2–4][o37] used here. Take a $K_4$-free marked core on $q$ points and list $r$ demands, each a vertex set inducing at least one triangle. Give every core point a private adjacent marker. For each demand make a leaf seeing just its markers among these points. At each internal node of a full binary tree on the leaves put a bare adjacent pair, seeing the leaves of the two child subtrees respectively. All added edges are bare. The cap is $q+r-1$. The core-marker pairs give at most $q$. With no leaf one takes at most $r-1$ more, and with $j>0$ chosen leaves there are $j-1$ branching nodes with neither point available, giving at most $r$ more. To exceed the cap one needs every pair occupied, forcing every selected leaf's demand. Equality in the cap is attained with the markers and one point per internal pair.

In particular every bare-free set of size $q+r$ contains some whole demand. Conversely, one can take **any core superset of a demand**, the markers outside that superset, the demand leaf and one compatible point per internal node. The only induced edges are on the chosen core set. If desired add the two guard classes of [37 §4][o37]. They contribute their common size $a$ to the cap, and any set one over cap still needs at least $q+r$ old points. The displayed candidates extend by the guard class with no contacts into the old graph.

**Four centres, arbitrary multiplicity.** Use the tripartite core of §2 and glue independent blow-ups of the rigid graph of §1 along every edge from $S$ to $Z$, with disjoint interiors. List every copy triangle and, for each edge $xy$ of $S$, the single demand $\{x,y\}\cup Z$. There is no partial signing, since after the copies every remaining edge has a triangle with just its two already blank spokes. Every marked erasure is critical by a copy triangle or the demand of the erased edge. Its other selected edges stay marked. Each edge of $S$ has exactly $k$ tips, all compulsory. Indeed an over-cap record on that edge must use its own demand. For a joint record on $S$ no copy triangle is allowed either, so all of $Z$ is again forced. Such records exist by the candidate with core set $S\cup Z$. Thus the strict saving of three in (4) applies as a deletion argument even on rigid marked-critical examples. Here one could hit with **one** tip, but charging two gives the larger matching saving.

**Why individual hits cannot be combined blindly.** Instead use centres $S=\{v,y_1,y_2\}$ with just $vy_1,vy_2$ inside, and two tips $z,w$, each joined to all three centres and missing the other tip. Glue as above on all six spokes. List every copy triangle, the two full books $\{v,y_i,z,w\}$ and one further demand $S\cup\{z\}$. The same rigidity and marked criticality proofs work. A record on just $vy_i$ must contain the corresponding full book, since the extra demand makes triangles on **both** edges. So $\{w\}$ hits both single-edge families. Yet the extra demand itself gives a joint record $\{z\}$.

This can defeat the actual return, too. Make the class of $z$ in each of its three attached copies larger than all other classes of that copy together. After deleting $S,w$ and the bare contacts, $z$ has only the same neighbours as its twins in each respective residual centre link. By the independent-set exchange of §1, every minimum residual cover avoids it. Even in the union of the three residual links, if an independent set misses $z$, remove its selected neighbours of $z$ and add $z$ and all its twins in the three copies. Each copy losing a point had no twin selected there and gains at least as many other twins as points lost. The classes share only $z$, so the gain is strict. Thus all minimum union covers also miss $z$. The candidate of the extra demand minus $S$ is independent, misses the bare contacts and has just $z$ from the core. It survives. The construction does not contradict [61, Double §2][dbl], whose cycle rule would charge **both** tips.

## 4. Tests on the pinned examples

* For the original book of [37, Obstruction][o37], the book leaf forces the whole book and all spokes retain their copy support. The guard classes add no triangles. Thus $h_g=h=1$ for every book size.
* For [61, Obstruction][o61] the slot count forces its distinguished $Z$ in every genuine witness at the spine, and its attached blow-ups make all the spokes thick. Hence $K=Z$ also for the full records. Neither family has first-failure order, so the asserted equality-lift demands cannot be inferred there.
* On the odd unicyclic rows in [64, Wheel §1][wheel] each private witness gives a singleton raw record for its tip. In particular when both triangles of a double belong to that component, $h=2$ even if there is a simultaneous two-tip witness as in [64, Pair §3][pair]. Private records from different rows need not share any exterior. This is precisely where one cannot infer compulsory incidence from one large record.

## 5. Finite controls

Run `python3 -B RamseyRelative/Parallel/79-tips/check.py` from the root. No dependencies are needed. The script enumerates subsets by forbidden pairs and triples and independently tests the same selections by bit masks of common neighbours, recomputing the erased graph. It checks the two small graphs of §1 and $K_{2,2,k}$ for $3\le k\le7$. Expected cap and record outputs are $4$ with raw $\{2\},\{3\}$ and genuine $\{2\}$, $5$ with both families $\{2\},\{2,3\}$, then $k+2$ with $k$ joint records, hit size two and loss six. The link and cover calculations also follow directly from §1 and §2. No general inference uses enumeration or a solver.

[r37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[o37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md
[o61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Obstruction.md
[dbl]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/Double.md
[wheel]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Wheel.md
[pair]: https://github.com/Drefetr/open-math-agents/blob/3d6e18b84202267b304026bfaca1abf3fc0c70d7/RamseyRelative/Parallel/64-thick/Pair.md
