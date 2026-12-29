# A single forced nonedge can decide the entire replacement

This is a paper construction and an exhaustive argument over all replacements. No graph catalogue, numerical Ramsey value, SAT solver or conjectural seed is used. The example has one nontrivial marked component and an exterior matching. It lies below first-failure order.

## 1. Statement

Fix a finite $K_4$-free graph $F$ with a triangle, all its edges marked, connected, and write $D\subseteq V(F)$. The construction below has these properties.

* Every exterior row has size at most two. All two-point rows share one point $z$. The underlying fixed-boundary problem has a solution **if and only if** $F[D]$ admits an edge colouring splitting every triangle. This criterion includes arbitrary relabellings within $A$ and arbitrary changes to its graph.
* Even without the colourability hypothesis, $|A|\le 2 S(G[A])$, and the numerical independence inequalities alone have a simultaneous solution. There is also an explicit triangle-free comparison of the full order at the stated cap if the cross pairs may change.
* Choose $F$ vertex-minimal without such a colouring and $D=V(F)$. Then **every one** of the forced nonedges $zx$ is pivotal. Keeping them all makes replacement impossible. Deleting either contact of any one of their two-point rows suffices, with the rest of the cut and all of $B$ fixed. Section 4 supplies such an $F$.

Thus failure of this local model can arise solely from enforcing the boundary independence conditions. All singleton rows remain part of the rank problem.

## 2. A marked component and an exterior matching

Choose $a\in V(F)$. Attach two triangles $apw$ and $puz$ with $p,w,u,z$ fresh. Put $f=|V(F)|$ and also attach $f+4$ disjoint pairs of fresh vertices, each pair forming a triangle with $p$. Apart from edges just specified add nothing internally. Call the resulting set $A$ and put $L=A\setminus\{z\}$. The set $A$ is connected by marked edges, and no new $K_4$ occurs since the additions meet earlier graphs at single vertices. The extra pairs only ensure the simple order bound. All $2(f+4)$ of their vertices together are safe. Hence
$$
 |A|=3(f+4)\le 2S(G[A]).
$$
Even a matching with possibly one isolate gives the order comparison on $A$ at its own rank.

Use a disjoint edge in $B$ for each of the following instructions. There are no other edges in $B$.

1. For every unordered **nonedge** $ij$ of $G[L]$ give the ends of its edge rows $\{i\},\{j\}$ in $A$.
2. For every $x\in D$ give the ends of its edge rows $\{z,x\},\varnothing$.

Write $m$ for the total number of edges in $B$ and take $C=m+3$. Each row is independent, and the two rows on every edge are disjoint. Every crossing edge is bare. All edges of the exterior matching are bare too.

For an independent choice $I$ from $B$ let $e=m-|I|$ be the number of edges skipped. At most $e$ nonedges of $L$ survive among the available labels. Indeed each surviving nonedge requires skipping its own edge of type 1. Delete one endpoint of every surviving nonedge, costing at most $e$ labels. This leaves a clique of $L$ and possibly $z$. A safe selection takes at most two from the clique and at most one more. This proves the cap with the original markings. Equality follows by using an extra pair, $z$, and one end of every matching edge avoiding those three labels. This is possible because the pair is adjacent and every edge of type 2 has an empty end. In particular $S(G[A])<C$, for example the many nonedges between different extra pairs already give $m>|A|$.

## 3. Exact solution criterion and independent check

For **any** triangle $Q$ of $F[D]$, choose one end from every matching edge avoiding $Q\cup\{z\}$. This works by the clique property on $L$ and the empty ends. With all $m$ choices made, the available labels are exactly $Q\cup\{z\}$. Indeed the available part of $L$ is a clique and $G[L]$ is $K_4$-free. The demand is three. Every edge $zx$ for $x\in Q$ is forbidden in $J$ by its two-point row. So $J$ must have an edge in $Q$. It cannot have all three since $J$ is triangle-free. Colour each edge of $F[D]$ by its membership in $J$. This splits every triangle. Pairs added elsewhere do not affect the argument.

Conversely, take one colour of a splitting on $F[D]$, add all $zx$ for $x\in V(F)\setminus D$, add $pw$, and add the edges of the extra pairs. Take no other edges. These parts are vertex-disjoint triangle-free graphs, and all rows are independent. Use the deletion of at most $e$ available labels from §2, with the nonedges still taken from the **original** $L$. A surviving old clique plus $z$ has independent rank at most three. Only a clique of size three with $z$ needs checking. It either contains a chosen edge of $F[D]$, has a vertex outside $D$ in a triangle of $F$ joined to $z$, or contains $pw$ or an extra pair. Thus every demand holds. The argument still works if the guards for $x\notin D$ are present as singleton and empty rows, or if one omits their independence conditions while retaining all their original rank tests.

In particular the star from $z$ to all of $F$ together with $pw$ and the extra pairs solves the numerical tests even with every guard present. Consequently even the separate order inequalities $|A_I|\le M(C-|I|)$ hold for every trace. With all guards relaxed to singletons by deleting one contact each, it gives a full-order triangle-free comparison. In the vertex-minimal example, relaxing just one guard at $x$ suffices by applying the construction to $D=V(F)\setminus\{x\}$. The proof tests every exterior choice again after the deletion, including any enlarged traces.

**A second exhaustive argument for necessity.** Work directly with an arbitrary triangle-free candidate satisfying the guards, independently of the compression or the clique reduction. Mark the edges of $F[D]$ red if present and blue if absent. If $F[D]$ is unsplittable, a monochromatic triangle exists. Red is impossible by triangle freedom. For a blue triangle, all four labels consisting of it and $z$ are independent. On every edge of the exterior matching at least one endpoint has no neighbour among the four, by checking the two edge types separately. Select such an endpoint independently on every edge. This gives an independent $(m+4)$-set in the proposed output. This dichotomy covers every choice of the other pairs of $J$ as well. In particular no finite search for an optimal rewiring is being inferred from failed attempts.

One may repeat the second type $r_x\ge1$ times per $x$, resetting $m,C$. If changes at the cut are **deletions only**, the exact minimum number of cross edges to delete for a triangle-free comparison at cap $C$, with $J$ free and $B$ fixed, is
$$
 \min_{D'\subseteq D:\ F[D']\ \mathrm{splittable}}
              \sum_{x\in D\setminus D'} r_x .
$$
Indeed let $D'$ consist of the still guarded vertices. Deletions keep every old avoiding choice available, so the necessity proof still applies. Each lost guard family required at least that many deletions. The converse changes only those families, deleting one contact per edge. This optional formula does not price changes in $B$ or arbitrary cross additions.

## 4. A self-contained existence proof

For clarity here is a finite partite construction of the required unsplittable $K_4$-free graph. The only word fact needed is proved first.

A combinatorial line is a word with a nonempty set of variable positions, filled with the same letter in all these positions as that letter ranges over the alphabet. For any $k,r\ge1$ some finite length guarantees a monochromatic line in every $r$-colouring of words on $k$ letters.

To see this, first for $k\ge2$ find a subspace of any prescribed dimension $d$ where changing a variable between the last two letters does not change the colour. A subspace has $d$ disjoint nonempty variable sets and fixed letters elsewhere. Use induction on $d$, starting with dimension zero. Take a suffix of length $r^{k^{d-1}}$ and colour each prefix by its vector of colours over all suffixes. By induction on the prefix with this finite number of colours, make the first $d-1$ variables insensitive for every suffix. In the suffix move from all next-to-last letters to all last letters, changing positions in order. The path has more words than there are colour vectors over the $k^{d-1}$ early assignments. Two words give the same vector. The intervening positions form the final variable, proving insensitivity. Now induct on $k$ for the line theorem, the single-letter case being immediate. Take $d$ large enough for the line theorem on $k-1$ letters with $r$ colours. Find the line on those letters in the insensitive subspace. Its last-letter instance has the same colour by successive insensitive changes. This proves the word fact.

Start with a six-partite graph having one vertex-disjoint triangle for each triple of parts, with no other edges. Treat each of the fifteen pairs of parts in turn. Given the current graph $P$, let $Y$ be its induced bipartite graph on the chosen pair of parts, with shores $Y_1,Y_2$. Form the bipartite graph with shores $Y_1^N,Y_2^N$ and coordinatewise adjacency, using the word length for alphabet $E(Y)$ and two colours. Edges correspond bijectively to words of edges, oriented by the shores. Every combinatorial line gives an induced copy of $Y$ by using the fixed endpoints at constant coordinates and copying each input vertex at every variable coordinate. Nonadjacencies are preserved because there is a variable coordinate.

For every line attach a fresh copy of $P$ along that induced $Y$, keeping all other vertices private in the corresponding parts. Add no other edges. A clique of size at least three uses a private vertex and then lies in one copy, since its part on the shared shores has exactly the induced edges there. The graph stays six-partite and $K_4$-free. In every two-colouring there is a copy of the preceding graph with the treated pair monochromatic by the word fact. Pass back through the fifteen operations in reverse, preserving the pairs already made monochromatic. The starting graph now has a colour per pair of parts. Among six parts a vertex has three same-coloured incidences, and between those three neighbours either that colour occurs or all three edges have the other colour. The corresponding original triangle is monochromatic.

Finally take a vertex-minimal unsplittable induced subgraph and remove its bare edges. The triangle system is unchanged. Every proper vertex subset is still splittable by restricting a splitting on that subset before edge removal. There is no isolate and only one component, since splittings combine across components. This gives the $F$ used above.
