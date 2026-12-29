# Private triangles and simultaneous defects

Use the [first-failure hypotheses](README.md). Here only the cap and minimality of the marked count at fixed order are needed. Write $M$ for the set of marked pairs, $\mathcal T$ for the old triangles, and $R(U)$ for the triangles incident with at least one pair of $U\subseteq M$. A **private witness** for a triangle $T$ is a $(C+1)$-set containing no old bare pair and having $T$ as its only old triangle.

## 1. Local descent and rank

Label some marked edges $+$ (erase) or $-$ (keep), leaving the others at zero. If every touched triangle has both signs, every minus edge becomes bare and every destroyed triangle contains one. A nonempty labelling of this kind would strictly reduce the marked count, with no new safe set. Call this forbidden labelling a **nonzero partial signing**. Conversely, any deletion of marked edges paying every destroyed triangle within that triple gives such a labelling, using $-$ on all newly bare pairs. Even with additions, if all old bare pairs stay bare and every old triangle is paid internally, the same conclusion applies to the net deletions and newly bare pairs. A reduction in the marked count forces an old triangle to be destroyed.

Give the triangle-by-marked-edge incidence matrix $A$ arbitrary **positive real weights** on incidences and zero elsewhere. For every such weighting, $A$ has full column rank. A nonzero kernel vector would split every touched triangle by signs. Conversely, signs splitting every touched triangle could be made a kernel vector for suitable weights by giving the two sign classes equal total weight separately in each row. It follows that
$$
 |R(U)|\ge |U| \quad(U\subseteq M),\qquad
 \sum_{j\ge4}(j-3)m_j\ge 2m_1+m_2,
$$
where $m_j$ counts pairs in exactly $j$ triangles. The second assertion counts the three incidences per triangle.

There is also a one-sided application. For $w\ne0$ with $Aw\ge0$, erase just the positive coordinates. Some are positive by full rank and positivity. Every negative coordinate becomes bare because every row touching it also meets a positive coordinate. Minimality therefore gives a newly safe $(C+1)$-set $W$. It has no old bare pair and at least one old triangle. **All** its old triangles are in the strict rows $(Aw)_T>0$ and none contain a negative coordinate. Indeed a zero row is untouched or has both signs. This applies separately to every such vector and allows the witness to vary.

## 2. A bound for deleting one specified edge

Fix $e=xy\in M$, write $m(e)$ for its multiplicity, and let $k(e)$ be the minimum number of old triangles in any safe $(C+1)$-set of $G-e$ with markings recomputed. For any $U\ni e$, restrict $A$ to columns $U$. Let $d$ be the nullity of the rows **off** the $e$-star, i.e. those not containing $e$. Then
$$
 1\le k(e)\le m(e)-d+1\le |R(U)|-|U|+1. \tag{1}
$$
In particular minimize the last expression over all $U\ni e$. One may use the ordinary zero-one matrix throughout.

**Proof.** In the off-star kernel take $w_e=1$ and $Aw\ge0$, with as few strict rows as possible. This is feasible by the unit coordinate vector at $e$. The tight star rows must cut the kernel down to dimension at most one. Otherwise choose a nonzero direction there with coordinate $e$ zero, preserving the tight equalities. By full column rank it changes a strict row. Choose its sign to decrease one and move until the first new equality, a contradiction. Thus at least $d-1$ of the $m(e)$ rows are tight. Counting off-star rows that can be nonzero on $U$ gives $d\ge |U|-|R(U)|+m(e)$.

Extend by zeros and take the witness in §1. Every old triangle inside it uses $e$. No such triangle can have a side $f\ne e$ of multiplicity one. Indeed the column of $f$ is supported only on that row. If $f\in U$, one could decrease $w_f$ to make that strict row tight. If $f\notin U$, it would remain present and turn bare on erasing $e$ along with the other positive coordinates. Thus erasing **only** $e$ leaves the witness safe as well. Any newly bare pair inside it would have to be such an $f$, since both endpoints of $e$ are present. This proves (1).

## 3. All tight rows are private

Call $U$ tight when $|R(U)|=|U|$. Every triangle in $R(U)$ has a private witness, a stronger quantifier than $k(e)=1$. The square block with rows $R(U)$ and columns $U$ is invertible. Solve with right side the unit vector at **any** one of its rows and extend by zeros. Section 1 gives the claim. The same argument works whenever the unit vector indexed by a single triangle is in the column space. For a specific row, existence of a partial signing splitting all other touched rows but failing there also suffices, by orienting its one nonzero sign there as $+$.

Tight sets are closed under union. This follows from submodularity of $|R(U)|-|U|$ and its nonnegativity. Delete the largest tight set of edges and all its incident rows. The remaining system has strict inequality for every nonempty subset of its columns, by adjoining the deleted set. It still admits no nonzero partial signing. In fact assign any proposed remaining signs values $0,\pm1$ and solve the removed square block to balance the removed rows exactly. The remaining rows have no removed columns. This lifts any partial signing. In particular the remainder, if nonempty, is noncolourable. We make no claim that this strict remainder is nonempty.

One useful consequence holds for each edge $e$ still present. On the remaining columns assign only $e$ a positive value. Solve the removed block as before. The witness from §1 has old triangles only among the **remaining** triangles on $e$. These rows have all their edges still present, and every remaining edge has at least two remaining triangles by strict inequality. Hence this witness also works for $G-e$.

## 4. Peeling and the two lowest multiplicities

Repeatedly erase a pair currently in just one triangle, removing its unique row. This uses the actual triangles on the surviving marked pairs. Keep columns even if isolated for purposes of the argument. Each prefix of pivots is tight since it touched exactly the removed rows. An isolated remaining column would contradict the inequality of §1 upon adjoining it to the prefix. In particular a row with two current singleton columns never occurs. Every peeled triangle is private in the **original** host by §3.

Write $K$ for the graph of edges left at the end of this procedure, ignoring old bare pairs. Every edge of $K$ is in at least two triangles of $K$. The procedure cannot make all edges disappear if $M\ne\varnothing$, since the other two edges of the last peeled triangle would have to remain. Reversing any step inserts an edge whose endpoints already see the third vertex. Thus **every originally marked vertex is in $K$**. The graph is independent of the order of pivots, since a subgraph of minimum edge multiplicity two can never lose its first edge.

The lifting argument of §3 applies to every tight prefix. In particular $K$ admits no nonzero partial signing. Every triangle component (triangles connected by shared edges) of $K$ is noncolourable. Every component of every nonempty link in $K$ is nonbipartite, since signing just the spokes of a bipartite component by its two shores would split all touched triangles. These links are triangle-free, so every marked vertex has degree at least five in $K$. Even **each component** of an original marked link contains such a surviving odd cycle. On reversing a pivot $xy$ at $z$, the links at $x,y$ each gain a leaf and the link at $z$ gains an edge between existing vertices. No new component can be born.

For a more explicit test, form a graph on the old triangles, joining two for each multiplicity-two edge shared between them. Record a stub on a triangle for each multiplicity-one edge. This is a simple graph since two distinct triangles share at most one edge. In a connected component of $j$ triangles the ordinary edges and stubs together number at most $j$ by §1. Hence the possibilities are

* a tree with at most one stub, or
* a unicyclic graph without stubs, whose cycle must be odd (alternating signs around an even cycle are forbidden).

Every tree with a stub and every unicyclic component gives a tight set, so **all** its triangles are private. In particular each original unique edge heads a separate tree. Its $j$ triangles have exactly $3j-2(j-1)-1=j+1$ incidences with edges of multiplicity at least three. No two unique edges can be connected by a chain of double edges.

These arguments concern constraints of the full host. The residual graph used to study the incidence matrix need not itself attain the cap or optimize anything at a new order.
