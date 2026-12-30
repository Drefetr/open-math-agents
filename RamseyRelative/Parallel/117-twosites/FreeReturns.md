# Independent choices on the one-edge examples

Take the **negative side** of [Supplement §3](Supplement.md) for every $t\ge21$, including the last edge $ja_1$. Write $k=|J|\in\{0,1,2\}$. The two sites have fixed rows on the unchanged $G[D]$. No return is required to contain $vw$. The findings below are paper results.

| Allowed additions to the retained exterior | $k=0$ | $k=1,2$ |
|---|---|---|
| Any labels outside $D$ | repair | repair |
| Only cycle and hub | impossible | repair |
| Cycle and hub plus at most one fresh point of $D$ | repair | repair |

The negative entry allows **independent adaptive choices** of four labels for either singleton and five for the double, arbitrary rows, marked spokes and either status of the site edge. It requires keeping every selected exterior point. Every positive entry also keeps every such point. Thus the minimum worst-case number of fresh exterior points with the seven-label menu is exactly one for $k=0$ and zero otherwise. This measures the cost of a restoration rule, not the safe cap of an arbitrary output.

Throughout, $P=\{y,l,v\}$, $F=P\cup\{w\}$, $W=\{a,u,v,l\}$ and $H=H_0\cup J\cup\{p\}$. Use the Bare return hypotheses in the [README](README.md). In particular $P$ returns to every ambient-safe exterior set. Each repair below adds two nonadjacent vertices. For each safe selection with exterior $E$ and sites $I$, the comparison exhibits a safe set in $G$ containing $E$ of size at least $|E|+3+|I|$. Hence $S(K)\le S(G)-3$ at order $|D|+2=n-13$. At a least failure with $\Delta_3(C)\ge13$ this exceeds the smaller-cap order bound $M(C-3)$. No additional induction on marks is used.

## 1. Two private returns

**General criterion.** Suppose $U_1,U_2$ are disjoint independent sets of four outside $D$, with no edges between them. Within each set the four vertices have the same neighbourhood on $D$ (no requirement elsewhere). Give site $i$ that common row $V_i$. Return $P$ with neither site, $U_i$ with site $i$ alone, and $U_1\cup U_2$ with both. One can take any five of the eight in the last case.

Each row lies in a vertex neighbourhood in a four-clique-free host, so it induces no triangle. The sites are nonadjacent, hence there is no new four-clique even on overlapping rows. An old edge marked in the output has a witness in $D$ or lies in a row and has all four corresponding witnesses in $G$. Thus the old selection is ambient-safe. A selected site rules out selecting any two adjacent points of its row. Every selected contact of that site must have a neighbour in the row, marking its spoke to **each** returning member of $U_i$ in $G$. This accounts for the recomputed marks, even when a spoke marked in the original graph becomes bare at the site. Independence of the returning union finishes the proof.

In fact the rows need not be identical within each class. The same argument works for $V_i$ the union of those neighbourhoods if it induces no triangle, every induced edge is marked in $G$, and every contact bare at any member of $U_i$ in $G$ is isolated in $G[V_i]$. These conditions still exclude every new conflict with the returns.

**Application.** Use the private sets $Y,L$ from [GuardFamily §1](../../JointRepair/GuardFamily.md). Their respective common rows are
$$
 A'\cup B'\cup c_Y\cup d_Y,\qquad
 A'\cup B'\cup c_L\cup d_L .
$$
Here the block letters denote parts. None of the changes in GuardFamily §4 or Supplement §3 alters those contacts or the independence of $Y\cup L$. In particular the proof works for all three values of $k$ on either side of the edge change. This resolves the examples using only outside labels, without needing any of the six cycle roots on either singleton.

## 2. A repair using the hub on both singletons

**General criterion.** Take independent rows $U,V$ and a safe outside quartet $W$. Require that every intrinsically safe exterior missing $U$ accepts $W$, and separately that every such exterior missing $V$ accepts $W$. It suffices to check each condition on the empty set, singletons and intrinsically safe pairs, because a new forbidden pair or triangle uses at most two exterior points. No site triangle occurs, so the old marks are precisely those intrinsic to $D$.

With both sites the exterior misses $U\cup V$. There are two useful ways to obtain the fifth unit.

* If $W$ contains $u$, $F+u$ is safe, and the rows cover $H$ and every exterior tip of an edge from $u$ to $F$, return $F+u$. Indeed $F$ returns by Bare and $u$ individually returns by the quartet test. The covered tips exclude all remaining conflicts.
* A point $b\in V-U$ with $N_D(b)\subseteq U\cup V$ supplies a fresh unit. Insert it into $E$ and use $W$. The enlarged exterior is intrinsically safe and still misses $U$, so the **first** singleton test applies. One can interchange $U,V$.

The second option uses an extra point only in the comparison with $G$. It leaves the site graph and every witness intact. The same proof works with different singleton quartets by using the quartet for the row still missed.

**Application.** Write $c=c_a$ for the first small-block singleton and use the shortened part $A_0$. Set
$$
 U=T\cup\{p,c\}\cup A_0\cup A_2,\qquad
 V=(H_0-\{j\})\cup\{p,c,s_u\}\cup A_1 .
$$
For $k>0$, $j$ lies in $J$, so the subtraction removes nothing. Both rows are independent. The only added contact from the hinge $j$ into $A_1$ is outside the second row at its $j$ end, and $hb_1$ has its $b_1$ end in neither row. Use $W$ for both singletons. It is safe since $u,v,l$ are independent with marked hub spokes. The remaining contacts on $D$ are as follows, with $Q_y=Q-\{q_0\}$.

| Root | Off $U$ | Off $V$ |
|---|---|---|
| $a$ | $d_a$ | $d_a$ |
| $u$ | $A_1\cup\{s_u\}$ | $T\cup A_0\cup A_2$ |
| $v$ | $H_0$ | $J\cup(H_0\cap\{j\})$ |
| $l$ | $B$ | $B\cup Q_y$ |

Every entry is independent with all spokes ambient-marked. In particular $us_u$ is witnessed by $q_0$, and $d_a$ misses the three returning roots. This proves both singleton tests.

The union covers all of $T,A,\{p\}$ and hence all $uy$ tips in $D$. There are no other edges from $u$ to $F$ in this family. If $k>0$ it covers $H$ as well, so return $F+u$ on the double. If $k=0$, use that same return whenever $j$ is absent. When $j$ is present take any $b\in H_0-\{h,j\}$. There are two choices, both in $V-U$ with $D$-neighbours only in $T\cup A_0\cup A_2$. The insertion argument gives $W+b$. No discard is needed.

## 3. Why zero insertions fail at $k=0$ on the seven-label menu

This proof uses local configurations only. An intrinsically safe exterior set **blocks $m$ returns** if it cannot be enlarged in $G$ by any $m$ of the seven. Such a set stays safe on the old points of the output since marks on $D$ can only increase. For a singleton site the only ways to stop it are a bare spoke to a member or a copied edge of the set (both ends in that row). For nonadjacent sites these are also the only ways to stop it on the double, applied to either row.

**Both sites must have a bare spoke to $p$.** Consider either site in isolation, even if joined to the other. Suppose $p$ has no bare spoke there. At least one of the adjacent $c_a,d_a$ has no bare spoke there either. Call it $e$. For each $b\in\{q_1,b_1\}$ the independent triple $\{p,b,e\}$ blocks four. Indeed $p$ forbids $u$ and the full pair $vw$, and $b$ forbids $xl$. Four would need the hub with $x,y,w$, which $e$ blocks through $ay$ or $aw$. Hence both $q_1,b_1$ must have bare spokes. Their neighbours $s_x,q_0$ respectively are absent from this row. Now $\{p,q_0,s_x\}$ can accompany the site. Its only edge has witness $z$, it forbids $u,x$ and the pair $vw$, and the hub can accompany at most two of $y,v,w,l$. This contradicts the four-label return. The two required bare spokes to $p$ preclude **any join** since it would mark both.

**One row must exclude $q_1$ and $q_0$ together by bare spokes.** Five of the seven must be cycle roots, since a hub allows at most three. The singleton $q_1$ forbids both $uy,xl$ in full, so the double needs a bare spoke to $q_1$ in some row $S$. That row omits its neighbours $h,j,s_u,s_x$ (here $j\in H_0$). Now $\{h,q_0,s_u,s_x\}$ blocks four. Its edges are $hq_0$ witnessed by $b_1$, and $q_0s_u,q_0s_x$ witnessed by $z$. It forbids $u,x$ and the full pair $vw$. Only $q_0$ can meet $S$, so its spoke must be bare. In particular $S$ omits $a_1,b_1$.

**The other row is forced in both directions.** Each of
$$
 \{a_1,b_1\},\qquad \{j,b_1\},\qquad \{h,a_1\}
$$
is independent, misses $S$ and blocks five by forbidding two disjoint cycle edges (respectively $uy,xl$ and $vw,xl$ and $vw,uy$). Thus the other row must give a bare spoke to $a_1$ or $b_1$. A bare $a_1$ omits $j$ by the added edge, forcing a bare $b_1$ by the second pair. A bare $b_1$ omits $h$, forcing a bare $a_1$ by the third. Both are therefore bare, excluding $h,j$ from that row.

Choose $a_0\in A_0,b_0\in B_0$. The other row omits both because $a_0b_1,b_0a_1$ are edges. The pairs $\{h,a_0\},\{h,b_0\}$ each block five by $vw$ and one of $uy,xl$. The first pair is an edge **supported by $b_1$ in $D$**, and the second is a nonedge. Since $h$ is in neither row, neither pair can be stopped by a site triangle. Thus $S$ needs bare spokes to both $a_0,b_0$, impossible because they are adjacent.

This proves the exclusion for arbitrary rows without assuming either singleton returns a particular root. At $k>0$ the step omitting $j$ from $S$ fails because the shared tip misses $q_1$. Section 2 uses exactly that freedom.

## 4. Checks and scope

From this directory run `python -B free_returns.py` with Python 3.10+ and assertions enabled.

~~~text
21 private 3, seven alone 2, one insertion 1, exclusion certificate 1
24 private 3, seven alone 2, one insertion 1, exclusion certificate 1
32 private 3, seven alone 2, one insertion 1, exclusion certificate 1
~~~

The script reconstructs the negative hosts, builds the actual outputs and checks four-clique exclusion. It recomputes safety in each graph and tests the transfers on all exterior sets of size at most two. This suffices for each fixed addition because a new conflict uses at most two retained points. For the zero-insertion five-root check with $k=0$ it restricts to selections missing $j$, and the insertion test covers the entire double line. For the lower bound it checks the local incidences and every proposed blocker against all relevant subsets of the seven. The proof in §3 handles all rows and both site-edge states. No finite-order certificate, numerical cap assumption for these hosts or Lean compilation is used.

General mixed hosts need not supply the common private rows or the two quartet tests and spare point used here. Whether the mixed hypotheses alone force a two-site repair remains open.
