# Traces on one fixed separator

Use the setting and notation of [the report](README.md). These are paper arguments. All contacts, traces and intersections refer to the same original graph until an edit is specified.

## 1. Extensions, exchanges and which choices coexist

In the notation of §2 of the report, let $V$ be any maximizing selection on $K-N_K(Y)$ and form
$$
 T=(S-u)\cup V\cup(Y-x).
$$
It is safe of size $C-1$. It is even intrinsically safe after removing both endpoints. Any support of a selected edge lost there would have made a triangle in the erasure witness, since neither endpoint is on a triangle using the bare pair. The two tops are $T+x,T+u$. The set $E(T)$ of outside vertices extending $T$ is a clique, since any two nonadjacent extensions could be added together. It has at most three elements by $K_4$-freeness and here **exactly** $x,u$, since their edge is bare. Distinct bare edges cannot reuse this $T$.

For any fixed top $U$ draw the exchange arcs $i\to v$ from $U$ to its complement when $U-i+v$ is safe. Every obstruction in $U+v$ must contain $i,v$, hence the arc is an edge. Each inside degree is at most two by the extension clique of $U-i$. Each outside degree is at most two by taking just one obstruction. A bare arc is isolated at both ends, using its two-element clique and the bare obstruction. The deletion witness realizes the arc in both directions on its two tops. For arcs forming a matching with independent outside ends **every subset** of the changes works. No forbidden pair or triangle can involve two of the new points and each individual change was allowed. These are the bare specializations of [61 §§1–2][61].

With $Y,x,u$ fixed one may take **any** $S$ satisfying (2) and any opposite maximizer independently. With several contacts on the same shore at $Y$, the latter can be held fixed. Restriction to $U\subseteq Y$ at the same level keeps $S$ but may require a larger opposite selection. For different label sets the witnesses coexist as choices on the same graph. There is no general simultaneous exchange unless the arcs occur on one top with the stated compatibility. In particular, selecting one witness per incident edge gives distinct tops containing a fixed endpoint and distinct tops missing it, by isolation.

## 2. Shared deficient-side contacts

Fix two $A$-rows $P,Q$ and put $D=P\cap Q$. For every $E\subseteq D$, some top has a nonempty trace on $P$ contained in $E$, or some top has a nonempty trace on $Q$ contained in $D-E$. Otherwise $P-E$ and $Q-(D-E)$ are disjoint independent hits, excluded by §1 of the report.

Let $p,q$ be the minimum sizes of the two kinds of nonempty traces contained in $D$, which exist by the endpoint choices of $E$. Then
$$
 |D|\ge p+q-1.
$$
Take $|E|=p-1$ for this bound. At equality every $p$-subset of $D$ occurs exactly as a trace on $P$, by taking $E$ that subset, and the symmetric assertion holds on $Q$. Thus a unique common contact is singleton-critical on **both** rows, possibly using different tops. If neither row admits a singleton witness, their intersection has size at least three, and at three all pairs occur on both sides. For any nonempty $Y$ and tree on its labels, write $p_{xy},p_{yx}$ for the two minima at each tree edge. Adjoining rows after their parents gives
$$
 \Delta_{f_A(Y)}(a)-1 \le |R_Y|
 \le \sum_{x\in Y}|R_x|-\sum_{xy\text{ in tree}}(p_{xy}+p_{yx}-1).
$$
The first inequality is the order test on $A-R_Y$. More locally, if $|R_x|=\Delta(a)-1+d$, every $(d+1)$-subset of $R_x$ contains a nonempty top trace. Deleting the rest leaves order $M(a-1)+1$. Thus at $d=0$ every contact has an actual singleton witness.

**One common top.** Suppose $R_x,R_y,R_z$ share $u$ and $R_z\cap(R_x\cup R_y)=\{u\}$. Suppose $G[N_A(u)]$ admits a proper three-coloring. There is a single $A$-top meeting the union of the first two rows only in $u$.

To see this, in the link take two independent color classes $E,F$ covering every link edge, putting every bare neighbor in $E$ by recoloring isolates. On the intrinsic graph $A-u$ add a three-site path with end rows
$$
 (R_x-u)\cup E,\quad (R_y-u)\cup F
$$
and center row $R_z-u$. Each old row through $u$ avoids the link. These rows are independent and disjoint along path edges. All new incidences are bare. Each row hits the intrinsic $a$-sets, which lift to $A$-tops missing $u$. The new order is $M(a)+1$, so an $(a+1)$-set must use both ends. Its old part is an intrinsic near off both end rows. It admits $u$ in $A$ since bare contacts and link edges are covered. This proves the claim under the stated coloring hypothesis.

The coloring hypothesis is automatic at $a=11$. Indeed $N_A(u)$ is safe and misses $R_x$, so has at most ten points, and is triangle-free. Here is a short proof of three-colorability on at most ten points. In a vertex-minimal counterexample the minimum degree is at least three. If the graph outside some closed neighborhood is bipartite, give the open neighborhood the third color and put its center in the bipartite part, a contradiction.

* At a vertex $v$ of degree at least four the exterior must therefore be a pentagon, with $d(v)=4$. Among its five distance-two pairs choose one having no common contact in $N(v)$, since each of the four contacts covers at most one such pair. Give $v$ and the intervening cycle vertex color three. Alternate colors one and two on the remaining path. Only its ends form a nonadjacent pair with different colors, so each contact in $N(v)$ can take color one or two.
* Otherwise the graph is cubic, of even order. The exterior of a closed neighborhood has at most six points and must contain a pentagon, so the order is ten. Off that pentagon the other five vertices span five edges by cubicity, hence form a pentagon or a square with a pendant vertex. Color the first pentagon properly with three colors. In the first case the crossing edges form a matching, giving nonidentical two-element lists around the remaining cycle. Start with a color missing from the preceding list at a change and finish greedily. In the second case color the pendant vertex first, leaving lists of size at least two around the square. Trim to pairs and use the same argument or alternate for identical lists.

For a fixed top $T$ and $u\in T$, at most **eight** labels can have $T\cap R_x=\{u\}$ since $T-u$ misses all those rows. More generally, at most eight rows can be covered by any two independent hits $I,J$. If they already cover eight, **every** other row must have one vertex with a neighbor in $I$ and a neighbor in $J$. Otherwise distribute its vertices to hits they do not see. The row is independent, so both enlarged sets remain independent hits. On any $Y$ with $h_B(Y)\ge2$, this same obstruction holds for a row whose removal leaves the others covered by $I,J$.

## 3. Repeated pairs on the full shore

For a $B$-contact $xu$, its possible pair partners are exactly the labels $y\ne x$ for which a $B$-top $V$ satisfies
$$
 V\cap P_y=\varnothing,\qquad V\cap P_x=\{u\}.
$$
Such a top already ensures privacy. Any common $A$-near off $R_x\cup R_y$ completes the witness. Thus **all** $B$-contacts have pair witnesses iff the system of $B$-rows is inclusion-minimal for the pair-hit tests alone. Erasing a single contact breaks a pair test exactly in the displayed situation, and hitting is monotone under additions. The second optimization gives minimality for the full family of cap tests, so this equivalence supplies a separate check.

A $B$-top misses at most one row. If $V$ misses $P_y$ and $u\in V$, put
$$
 I=\{y\}\cup\{x:V\cap P_x=\{u\}\}.
$$
These are exactly the labels missed by $V-u$. Thus $|I|\le9$ by (5). If $|I|\ge3$, every triple in $I$ has $f_A\ge2$ by (1), so $L[I]$ is a clique. Each row in such a triple needs a vertex seeing both other rows by the distribution argument of §2. Moreover $V-u$ has **only one** extension on $B$. Two extensions each hit all but at most one label of $I$, so share a row if $|I|\ge3$. This contradicts adjacency of extensions and independence of that row. At $|I|=2$ two extensions must hit opposite single labels, and a third is impossible.

Fix instead $V$ missing $P_y$ and $H\subseteq Z-y$ with $f_A(H+y)=1$. For each $J\subseteq H$, removing $P_J$ from $V$ shows
$$
 |V\cap P_J|\ge f_B(J+y)\ge |J|.
$$
Hence the traces in $V$ admit distinct representatives by Hall. In particular singleton traces there are distinct. Choose a common $A$-near off $R_{H+y}$. With $V$ and $y$ it forms one top, and those singleton contacts give a matching of exchanges on it with independent outside ends in $H$. All subcombinations are valid.

**Different witnesses at one label.** For nonempty $D\subseteq P_x$ choose a pair partner $y_u$ and witnessing $B$-top $V_u$ for each $u\in D$, when available. Put $W_u=V_u-u$, $Q=\bigcap_{u\in D}W_u$ and $J=\{x\}\cup\{y_u:u\in D\}$. Then
$$
 |Q|+|D|\le b-\max_{H\subseteq J}\bigl(f_B(H)-|D\cap P_H|\bigr). \tag{8}
$$
Indeed $Q$ misses $P_J$. It admits all of $D$ together because $P_x$ is independent and each single addition occurs in its own $V_u$. Now remove $D\cap P_H$. The resulting safe set avoids $P_H$, proving (8). For $u,v$ assigned different partners with neither touching the other's partner, the common part of their two nears has at most $b-3$ points by the pair hit. Thus nears differing by just one point require a repeated partner or a cross-incidence. At $|Q|+|D|=b$ there is an actual new top $Q\cup D$ with trace $D$ on $P_x$. For repeated partner $y$ this top misses $P_y$. The same partner can be used at many contacts, but their near sets are distinct.

**A singleton row.** If $P_x=\{u\}$, every other $P_y$ misses $u$ since the two rows jointly contain an edge. Every top avoiding $P_y$ contains $u$, witnessing $xu$ on that pair. On $B-u$, of order $M(b)-1$ and rank $b$ by the top avoiding $P_x$, all other rows are hits. The two-site argument forces their pairwise intersections and a common near for each pair. Thus $f_B(\{x,y,z\})=1$ for all distinct $y,z\ne x$ and $L$ is complete.

## 4. Joint changes

For arbitrary replacements $R'_x,P'_x$ by independent rows, use (1) of the report for every $Y$ with the **new** unions. With fixed shores it is equivalent to requiring, for all safe $S\subseteq A,T\subseteq B$,
$$
 |\{x:R'_x\cap S=P'_x\cap T=\varnothing\}|
 \le a-|S|+b-|T|.
$$
All those labels can be added together, so the test is necessary and sufficient. A smaller total row size would contradict the second minimum.

**A minimum independent transversal for each row.** Keep shore $K$ and its rows fixed and edit rows on $H$ of rank $r$. For $1\le k\le r$ let $\mathcal D_k$ consist of the globally minimal sets for $h_K\ge k$. The original host ensures $h_K\le r$. It suffices and is necessary to check $f'_H(D)\ge k$ on just these families. Indeed for any positive $h_K(Y)=k$ take $D\subseteq Y$ minimal at that threshold and use monotonicity of the new loss. For simultaneous changes of any number of rows, this means every safe $(r-k+1)$-set must hit the union of the **new** rows on each $D\in\mathcal D_k$.

In particular fix a single row $I=N_H(x)$. Form one family of sets on $H$ by collecting, for all $k$ and all $D\in\mathcal D_k$ containing $x$, the safe $(r-k+1)$-sets avoiding $N_H(D-x)$. An independent replacement for $I$ works exactly when it hits every member of this family. Thus $I$ has minimum cardinality among independent transversals. Moreover each $u\in I$ has a private member meeting $I$ just in $u$. Such a member is exactly the contacted selection (2) on its indexing $D$. Indeed it forces $f_H(D)\le k$, hence equality since $h_K(D)=k$.

For any nonempty $E\subseteq I$, take just the members disjoint from $I-E$. Every independent transversal of these members outside the closed neighborhood of $I-E$ has size at least $|E|$, by combining it with $I-E$. In particular for two removed contacts **every common point** of those members must see the retained row. This tests members meeting both removed contacts as well as each one's private members. If the family has no such common point, this argument alone gives no simultaneous replacement.

For the $A$-rows, keeping an inclusion-minimal hit in each simultaneously still passes all demands at level one. For the $B$-rows, level one gives exactly the pair tests. Even if every $B$-contact has a private member at level one, choosing different independent transversals still requires the higher levels.

For a whole-shore change take an actual triangle-free extremizer of order $M(a)$ and remove a vertex $v$. On this one graph give every label the old row of $v$. The rank is $a$ by $\Delta(a)\ge4$ and the nonempty losses are all exactly one. The upper bound on the loss follows by the two-site argument, the lower bound by returning $v$. This removes marks and preserves the cap exactly when $F_B(Z)\le1$. That test fails by (5). Predicting a different loss for different subsets is insufficient to justify a replacement.

**Trading all contacts of one vertex.** For $u\in A$ let $D=N_Z(u)$ and pick $z\notin D$. Erase all $u$–$D$ contacts and join $u$ to $P_z$ in $B$. These edges are bare since $P_z$ is independent, $u$ has lost all label contacts and there were no cross edges. There is no other marking change. The new cap exceeds $C$ exactly when some $Y$ meeting $D$ satisfies
$$
 g(Y)=0,\quad f_B(Y+z)=f_B(Y),\quad
 \exists S\subseteq A\text{ safe},\quad u\in S,\quad
 |S|=a-f_A(Y)+1,\quad (S-u)\cap R_Y=\varnothing.
$$
Indeed any violating set uses $u$ and a former contact. Dropping $u$ leaves an old top, and the $B$ choice must also avoid $P_z$. Conversely a maximizing $B$ choice off $P_{Y+z}$ completes this set. If $|D|>|P_z|$, such a violation is forced by minimality. At $f_A(Y)=1$ the selection $S$ is a top, so $Y\subseteq D$ and (1) on $Y+z$ forces $f_A(Y+z)\ge2$. Thus if $L[D+z]$ is bipartite and the exchange saves contacts, it forces a joint obstruction with $f_A(Y)\ge2$. Multiple lost spokes may participate and a single-edge conclusion would require privacy.

[61]: https://github.com/Drefetr/open-math-agents/blob/65c7c0d59dff685cf7f57bc167385a6d3b358608/RamseyRelative/Parallel/61-critical/README.md
