# Recovering original maxima from boundary requests

**Result.** Leave one root out of the [boundary matching test](BoundaryForests.md). The output can now exceed the intended smaller cap by at most one. Every excess decodes to a maximum in the original graph omitting the designated root. Ramsey order gives a joint transversal bound on these witnesses. For one root the result tests whole cycles of compatible requests, with independently chosen additional contacts. A family with a gap growing linearly in the boundary size separates the test from all the forest inequalities together.

## 1. Removing one root from the matching calculation

Use a single [first failure](StructuralGuide.md) of order $M(C)+1$ and safe rank $C$. Safety excludes triangles and bare edges. Use independent roots $A$ of size $C-k$ with $0<k<C$. Every intrinsically safe set of $G[W]$ can take $A$ in $G$, and $\ell=M(k)-|W|$. Take independent labels $U$ outside $A\cup W$. Delete $X\subseteq W$ and put $P=W-X$. Write $D(B)$ and $R(B)$ for the neighbours of $B\subseteq U$ in $A$ and $W$ respectively.

Fix $r\in A$. For $S\subseteq U$ write
$$
 h(S)=|S|-\nu(S,A),\qquad g(S)=|S|-\nu(S,A-\{r\}).
$$
By Hall these are the maxima over $Y\subseteq S$ of $|Y|-|D(Y)|$ and $|Y|-|D(Y)-\{r\}|$ respectively. Thus $h\le g\le h+1$. For each intrinsic safe $T$ of $G[P]$, let
$$
 L=L(T)=\{z\in U:R(\{z\})\cap T=\varnothing\},\qquad d=k-|T|.
$$
Then $h(L)\le d$. Indeed $T$ takes $A$ and we can replace $D(Y)$ by $Y$ for every $Y\subseteq L$.

Take $m$ new independent sites. At each choose a group $B_i\subseteq U$ and an independent row $J_i$ in $G[P]$ containing $R(B_i)-X$. Require
$$
                    \#\{i:B_i\subseteq S\}\le g(S)
                       \quad\text{for every }S\subseteq U.           \tag{1}
$$
Equivalently the lists admit distinct representatives even after removing any labels matchable into $A-\{r\}$, by the [same Hall argument](BoundaryForests.md#2-an-exact-compression-formula). Join each site to its row. All new edges are bare. The output $H$ retains the intrinsic conflicts of $G[P]$ and is four-clique-free.

## 2. Exact decoding and a cover bound

Put $I(T)=\{i:T\cap J_i=\varnothing\}$ and $V(T)=\bigcup_{i\in I(T)}B_i$. For each $T$, abbreviate these to $I,V$. Then
$$
 |I|\le \#\{i:B_i\subseteq V\}\le g(V)\le g(L)
                  \le h(L)+1\le d+1.                               \tag{2}
$$
Consequently $H$ has rank at most $k+1$. Its $(k+1)$-sets are **exactly** the records $T\sqcup I(T)$ for which all inequalities in (2) are equalities. All available sites must occur. In fact even every group contained in $L$ must have its site available, by applying (1) to $L$.

For every record, take any maximizer $Y\subseteq V$ for $g(V)$. It has $r\in D(Y)$, since otherwise $h(L)\ge g(V)$. Therefore
$$
                  T\cup Y\cup (A-D(Y))                              \tag{3}
$$
is originally safe, omits $r$, and has size $|T|+|A|+g(V)-1=C$. The use of $V$ confines the replacement to actual active groups.

Let $\mathcal E$ be these records on the disjoint union of old points and site indices. Then
$$
                         \tau(\mathcal E)\ge m-\ell-|X|.             \tag{4}
$$
Indeed after deleting a cover from $H$ any intrinsic safe set was safe before deletion. The residual rank is at most $k$, so the order is at most $M(k)$ by smaller-cap comparison. This proves (4). Conversely a cheaper cover constructs the reduction directly. A record need not survive deletion of a supporting tip, so a cover is sufficient for this construction and may overprice physical deletion.

### Forcing all active labels into the maximum

A circuit here means a minimal set of labels not matchable into $A-\{r\}$. If every $B_i$ is a union of circuits, **every** maximizer above equals $V$. To see this, for $z\in V$ take a circuit $Q\subseteq V$ containing $z$. Start with a matching of $Q-z$ and augment within $V$ to maximum cardinality. Augmentation preserves saturation of all previously matched left vertices. Hence $z$ stays exposed, since saturating it would match $Q$. This gives $g(V-z)=g(V)-1$, proving the assertion.

In this case all extra labels $L-V$ can simultaneously be matched into $A-D(V)$. For $B\subseteq L-V$, use $h(L)=|V|-|D(V)|$ on $V\cup B$ to get $|D(B)-D(V)|\ge |B|$. This additional matching is for the very same selection.

## 3. Forcing cycles in a single original maximum

Let $r$ be unmarked, $A=\{r\}$, $U=N_G(r)$ and $W$ the rest. Thus $k=C-1$ and $\ell=|U|-\Delta_1(C)$. Assume the rows $R_z=R(\{z\})-X$ are individually independent, as happens when the labels are unmarked. Take one site per label, $B_z=\{z\}$, and choose **any** independent $J_z\supseteq R_z$ in $P$. All groups are circuits and (1) holds. Equations (2)-(4) become the following exact test.

* Use all intrinsic $T$ in $G[P]$ with nonempty $L(T)$ such that $T\cup L(T)$ is an original maximum and $T$ avoids $J_z$ for every $z\in L(T)$.
* On old points and labels these very sets have transversal number at least $q=\Delta_1(C)-|X|$.

Indeed $g(L)=|L|$ and $h(L)=|L|-1$ for nonempty $L$. Equality forces $I=V=L$. The converse follows by counting. In particular extra contacts can be chosen separately for each label, but the resulting constraints must all hold in one maximum per record.

Join labels in $K_X$ when the union of their two rows is independent. In each component choose a cycle, allowing a single vertex or a doubled edge. Direct the cycle cyclically, and all other vertices along a tree or forest toward it. More explicitly every vertex has a successor $f(z)$ and iteration reaches the chosen cycle of its component. Use any independent extension
$$
                        J_z\supseteq R_z\cup R_{f(z)}.
$$
Every record is closed under $f$ on its labels. Hence touching a component forces **its entire chosen cycle**, with every veto on the cycle, into the same test. One cycle vertex per component hits all records, recovering the forest bound.

Call a component good if for every choice of its cycle and independent extensions on that cycle there exists an intrinsic $T$ giving an original maximum $T\cup L(T)$ with the entire cycle in $L(T)$ and all its extensions avoided by $T$. Other components are unrestricted in this definition. **At least $q$ components must be good.** Choose a failing prescription in each bad component simultaneously. None can be touched, and one vertex per good cycle is a cover. More generally a common old-point cover of the surviving records can replace some of these cycle vertices at the same price in (4).

At forest equality, when the number of components equals $q>0$, fix all prescriptions and designate any one component. Delete one cycle vertex in every other component from consideration. This costs $q-1$, so some record avoids them all. Its labels lie solely in the designated component and contain the whole prescribed cycle. In particular any path whose ends are compatible can be forced in this way. No assertion combines maxima from different prescriptions.

## 4. A separation from all forests

For $t\ge2$ take one root with $2t$ independent neighbours in partner pairs $a_i,b_i$. In $W$ put $t$ independent edges $x_jy_j$, with every $a_i$ seeing all $x_j$ and every $b_i$ seeing all $y_j$. For every unordered pair of labels from different partner pairs put one more disjoint edge in $W$, one endpoint seen by each respective label. Use no other edges. The graph is triangle-free. Let $k$ be the number of old edges.

For any selected labels $S$, the old independence loss is exactly the number of old edges covered at both ends by their rows. When $S$ meets multiple pairs its cross-pair edges alone cost at least $|S|-1$ by connectivity of the complete multipartite graph. Within a single pair selecting both costs $t$. Thus the full rank is $k+1$, attained with the root. **No maximum contains a partner pair.** With several pairs present the $t$ common edges are an additional loss whenever a partner pair occurs.

Even at a hypothetical slack of zero every forest inequality holds for every deletion. Each compatible cross-pair edge needs its own fresh deletion. If any partner pair is compatible, all $t$ common edges must have been hit as well, paying for up to $t$ partner edges. This actually pays for all compatible edges, cyclic or otherwise.

Now delete the $t$ points $x_j$. The compatibility graph consists of the $t$ partner edges. Direct each both ways. No record can touch any component. All $2t$ sites work at cap $k$, a net gain of $t$ over $|W|$. By contrast the forest construction alone has net gain at most zero for every deletion. The old graph itself even has a maximum avoiding any prescribed independent row, by choosing one end per edge. The control is below first-failure order, as the new construction itself proves $\ell\ge t$. It separates the tests without supplying a counterexample to the order hypothesis.

[Checks](maximum_requests.py) test matching, decoding, and the separation. The universal step still needed is to show that some cut and simultaneous prescription have a cheap cover of their actual records. These are symbolic paper arguments.
