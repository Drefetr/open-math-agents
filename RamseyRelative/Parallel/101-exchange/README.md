# 101 · Erasing a mark by simultaneous bare insertions

**The unrestricted comparison remains open.** There is an exact reduction after the common completion of [80 §3][80]. For each marked edge only two disjoint rows of targets remain. Fixing the exterior of a witness recovers **all** its possible tips and **all** its traces on those rows. This gives both a strict descent class and a count of the old witnesses lost to an exchange.

* If one row has the same nonempty available vertex set in every genuine fibre, and its induced graph is bipartite, it alone gives strict descent unless **every component is a balanced complete bipartite graph**. This holds also for graphs with independence number plus matching number equal to the order. In the exceptional case each component needs an exterior-supported perfect matching in **every** fibre. See §§3–4.
* With varying fibres, (5) counts disjoint families of switched witnesses, even across different missed witnesses with the same exterior. Equations (6)–(8) give simultaneous restrictions on every expensive edge. These use the old bare costs, the locations of added pairs and the full records, including thin spokes.
* [Chains.md](Chains.md) gives an exact decomposition before completion, a recolouring bound with a separate charge at each layer of a path, and a two-point test for varying fibres. [Example.md](Example.md) gives a spanning family where every compulsory list is empty and every far matching fails. Two simultaneous stars outside the intersection suffice. Conversely, even if each witness contains a far pair, simultaneous insertion can fail with a compulsory tip or with just the two ends compulsory. The latter examples are below extremal order.
* [Checks.md](Checks.md) separates paper proofs, finite controls and the five Lean results. No exhaustion is a premise of the theorems.

**Follow-up on a single $K_2$.** [Balanced.md](Balanced.md) proves that a fixed available balanced component preserves the literal tip records under insertions on it, yet the two link covers let one replace $h_I$ in (8) by **one**. At cost one, simultaneous exchanges of covered vertices for exterior supports and residual triangle tests can save the last unit. [BalancedChecks.md](BalancedChecks.md) gives the new Lean results, three spanning controls and reproduction instructions.

## 1. Setting and scope

Graphs are finite, simple and $K_4$-free. A marked edge belongs to a triangle. A bare edge belongs to none. A safe set contains no triangle or bare edge. $S$ denotes maximum safe size, and a top attains that size. Use the current graph's markings, including after erasure. A set safe intrinsically on an induced domain is safe in the host because all its edge supports persist.

Write $M(r)=R(3,r+1)-1$, $M(0)=0$, $\Delta_j(C)=M(C)-M(C-j)$. Suppose $C$ least with a failure of $S(G)\le C\Rightarrow |G|\le M(C)$. Take order $n=M(C)+1$ by restriction and **minimize marks globally** at cap at most $C$. The cap is exactly $C$ by smaller-cap order comparison. [94 §§1,4,7](../94-synthesis/Bridge.md) gives $C\ge12$ and in every nontrivial marked component a thick edge $xy$ with $k_x+k_y\ge\Delta_2(C)+1$, where $k_v$ is the degree minus the maximum independent size among marked neighbours. Call such an edge expensive. A triangle-free failure is impossible by definition of $M$. We require neither a separator nor any secondary optimum.

For any marked $e=xy$ use $H=G-e$, $\mathcal W_e(G)$ all intrinsic safe $(C+1)$-sets of $H$, and $K$ their intersection. Put $Z=N_G(x)\cap N_G(y)$ and $L=\{z\in Z:xz\text{ or }yz\text{ is thin}\}$, where thin means just one triangle and thick means at least two. The tips $Z$ are independent by $K_4$-freeness.

As in [37 §2][37] and [79 §1][79], a **raw** set has size $C+1$, no original bare edge and all its original triangles through $xy$. There must be such a triangle in each raw set, so it contains both ends and a nonempty tip record. Genuine witnesses are exactly the raw sets avoiding $L$, since the only new bare edges are the thin spokes. Dropping either end gives an original top, and the same argument bounds the size of any set with the raw prohibitions by $C+1$. Erasure strictly decreases marks. Thus minimality gives a genuine witness. Erasing a thin spoke instead gives a raw set with just its one old triangle, hence a singleton record for that tip. The full record transversal number is $|L|+h_g$, with $h_g$ the genuine transversal number. These statements apply afresh at every feasible enlargement with the same marks.

Call a pair far if absent with no common neighbour, allowing infinite distance. A set $F$ of absent pairs is legal over a host exactly when

1. every pair is far in that host,
2. each $F$-neighbourhood is independent in that host,
3. $F$ is triangle-free.

These exclude respectively triangles using one, two and three additions. No new $K_4$ can appear. The inserted edges are bare and no old marking changes. Safety just filters out sets containing an added pair. Thus hitting all of $\mathcal W_e(G)$ by legal insertions over $H$ gives a graph at cap at most $C$ on the same order with strictly fewer marks. **Only this last contradiction** needs minimality in the insertion test. No bare pairs are erased here.

## 2. A common first batch and exact remaining choices

Choose a legal $F$ over **$G$** hitting the most distinct sets in $\bigcup_e\mathcal W_e(G)$, then with fewest pairs. Write $G^*=G+F$. It has the same marked graph and still satisfies the cap, hence is again a global minimizer. In fact over any legal enlargement the erasure families are precisely

$$
\mathcal W_e(G^*)=\{W\in\mathcal W_e(G):\tbinom W2\cap F=\varnothing\}.
\tag{1}
$$

The old triangles and thin spokes are unchanged. For an old bare edge $d$ the same formula holds for its deletion witnesses, since these are the triangle-free sets of size $C+1$ with exact old bare support $\{d\}$. An old bare witness can disappear. Each $f\in F$ has a different old marked-erasure witness $W_f$ containing just $f$ of $F$, by the size tie-break. A set in several families is charged only once in this common choice. Let $f_e$ count these chosen sets belonging to $\mathcal W_e(G)$.

Every pair in every survivor has distance at most two in $G^*$, else one more pair improves coverage. In the rest of §§2–5 use $G^*$ for neighbourhoods and put $H^*=G^*-xy$. Define

$$
 A_x=\{t\ne x,y:yt\text{ marked and }xt\text{ far in }H^*\},
 \qquad A_y\text{ symmetrically},\qquad A=A_x\cup A_y .
$$

Every far pair inside a surviving witness has form $xt$ with $t\in A_x$ or $yt$ with $t\in A_y$. Indeed the lost path must use $xy$, the pair $xy$ itself still has a tip, and the opposite edge on a lost path inside the witness cannot be bare. A point of $A_x$ misses $x$ and all of $N(x)-y$. Thus the two rows are disjoint and anticomplete, and both miss all tips. Each induces a triangle-free graph in the opposite neighbourhood. Put $J_s=G^*[A_s]$ and $J=J_x\sqcup J_y$.

**Exact test.** After the first batch, any further legal full hit can be reduced to installing $xt$ for $t\in I_x$, $yt$ for $t\in I_y$, with $I=I_x\cup I_y$ independent in $J$ and meeting every surviving witness. Discard all pairs internal to no survivor, then use the preceding description. Conversely every such independent choice is legal by the three tests. This is exact for this first batch. Maximizing the first coverage need not preserve all opportunities for a full hit from $H$. See [Chains §1](Chains.md) for the unrestricted decomposition.

In particular compulsory tips provide **no additional useful colour at this stage**. If a target in $A$ were compulsory, its far pair would already finish the proof. A compulsory tip gives $h_g=1$ here. When the intersection is just the two ends, $h_g\ge2$. Both assertions concern the survivors, whose intersection may have grown.

## 3. The fibre and its supports

**Reusable lemma.** Fix the exterior $R=W\setminus(\{x,y\}\cup Z\cup A)$ of any raw set of $G^*$. Starting with $R+x+y$, let $Z_R$ and $P_s\subseteq A_s$ be the individually admissible tips and targets for the raw prohibitions of §1. Write $P=P_x\cup P_y$. The complete family at this exterior is

$$
 \{x,y\}\cup R\cup Z_R\cup T_x\cup T_y,\qquad
 T_s\text{ any maximum independent set of }J_s[P_s].
 \tag{2}
$$

All sets here are genuine exactly if $Z_R\cap L=\varnothing$, otherwise none is. In particular, within a genuine fibre $\alpha(J[P])=C-1-|R|-|Z_R|$.

**Proof.** Tips are independent and miss the targets. Two adjacent targets on a row make a forbidden triangle with the opposite centre. There are no further mixed prohibitions, since the selected targets and tips together are independent. All individually admissible tips can be used simultaneously. The size bound $C+1$ and existence at that size force every tip and both maxima, and every choice works. This proves (2) including for the raw records before demotion.

There is a stronger support test. Define $P_s^0$ to be all $t\in A_s$ with $R+t$ safe in $G^*$, **ignoring both centres**. On $P_s^0$ retain only those $J_s$-edges having a common neighbour in $R$, giving $D_s^R$. Each support is off both closed neighbourhoods. For $s=x$ this follows from farness at $x$ and the impossibility of a $K_4$ with $y$. Every retained edge is thick. Then

$$
 P_s\subseteq P_s^0,\qquad
 \alpha(D_s^R)=\alpha(J_s[P_s^0])=\alpha(J_s[P_s])=|T_s|.
 \tag{3}
$$

Indeed drop $y$ from the raw set for row $x$, obtaining a top in $G^*$. Replace $T_x$ by any independent set of $D_x^R$. Each internal edge still has its old support $y$ in the graph. No triple within the row is a triangle. A triangle on two replacements would need a support in $R$, and one on a single replacement is excluded by the $P_x^0$ test and anticompleteness to $x,Z,T_y$. The cap bounds the replacement by $|T_x|$. Inclusions give the other direction. Exchange $x,y$ on the other row.

For every independent insertion $I$ and every missed $W$, **on that same exterior** there is a matching from $I_s\cap P_s^0$ into $T_s$ in $D_s^R$. For each subset, its neighbours in $T_s$ must be at least as numerous, else swapping them in the last top improves its size. Apply Hall's theorem. Each $t\in A_s\setminus P_s^0$ is blocked by a bare edge or triangle with $R$ alone. For $s=x$ a bare contact misses $y$ and a blocking triangle cannot have both other points seeing $y$. Both types therefore need a neighbour in

$$
 R_0=R\setminus(N[x]\cup N[y]).
$$

Together with (3) this proves $A\setminus W\subseteq N(R_0)$, where $N$ here denotes the union of open neighbourhoods. Contacts can repeat. Mere distance via the opposite centre cannot supply these supports.

## 4. A uniform class giving strict descent

Suppose on one row $s$ the available set $P_s$ is the same in every **genuine** fibre, with graph $B=J_s[P_s]$. The rest of the witness may vary arbitrarily. Suppose $\alpha(B)+\nu(B)=|B|$, where $\nu$ is matching number. This includes all bipartite graphs by König's theorem.

**Theorem.** This row alone admits a legal full hit if and only if $B$ is not a disjoint union of balanced complete bipartite graphs $K_{r,r}$, $r\ge1$ (allow the empty union). In the exceptional case, for each genuine $R$ every such component has a perfect matching with supports in $R_0$. Thus a single exceptional component lacking these supports is impossible.

**Proof.** By (2) we seek an independent blocker of all maximum independent sets of $B$. Fix a maximum matching. Every maximum independent set takes every unmatched point and exactly one per matched pair. An unmatched point therefore suffices. Otherwise let $u'$ denote the mate of $u$. If some edge $uv$ has nonadjacent mates, install $u',v'$. Avoiding both would force $u,v$. If no such edge exists the mate involution preserves adjacency in both directions. It sends a maximum independent set onto its complement, giving a bipartition.

Write the pairs as $a_i b_i$ in that bipartition. Draw $i\to j$ for each $a_i b_j$. Taking $a_i$ forces $a_j$ along any such path. If $i$ reaches $j$ but $j\to i$ is absent, $\{b_i,a_j\}$ is independent and blocks every maximum by propagation. Otherwise every weak component has all directed pairs. Indeed each arc reverses and each path implies its reverse arc. This gives precisely the stated bicliques. On each biclique any independent insertion misses a whole shore. Choosing these shores together realizes a missed maximum in (2).

Finally $D_s^R[P_s]$ has independence number $\alpha(B)$ by (3), including when $P_s^0$ is larger. Each component separately must retain independence number $r$ since deleting edges cannot decrease it. König's theorem inside the two shores gives the supported matching. This proves the theorem.

The same strict test works on the union of the rows if $P$ is constant. For varying sets, each fibre with $\alpha+\nu$ equal to its order admits a test by one or two points **from the proposed insertion itself**. Choices across fibres must have independent union. [Chains §3](Chains.md) proves this and gives the general version using omitted matching slots.

## 5. Lost witnesses on the same labels

Take any independent $I$ as in §2. Write $\mathcal U$ for the witnesses of $H^*$ missing $I$. For $W\in\mathcal U$ write $T=T_x\cup T_y$ in (2) and set

$$
 Q_W=\{s\in I\cap P: |N_J(s)\cap T|=1\}.
$$

For $s\in Q_W$ write $t_s$ for that one neighbour. By the Hall test in §3 all $t_s$ are different, with edges supported in $R_0$. For **every** subset $B\subseteq Q_W$, replace $\{t_s:s\in B\}$ by $B$. This is another maximum trace in (2), with exactly $B$ in $I$, unchanged tips and unchanged $R$. In particular each singleton yields a private witness for its occupied target.

**These families are disjoint over all missed witnesses.** From an output trace $U$ read $B=U\cap I$. Each removed $t_s$ is outside $U$, adjacent to $s$ and misses $U-s$. It misses the retained old trace by independence and misses the other inserted points by distinctness of their unique neighbours. Two possibilities for $t_s$ would be nonadjacent by triangle-freeness of $J$, so both could replace $s$ in $U$, exceeding the maximum. Hence the output recovers the entire input. The exterior fixes the available graph even when several fibres use the same tip set.

One can count more switches. In fibres with $\alpha(J[P])+\nu(J[P])=|P|$ put

$$
 \mathcal B_W=\{B\subseteq I\cap P: |N_J(B)\cap T|=|B|\}.
 \tag{4}
$$

Else use $\mathcal B_W=2^{Q_W}$, the power set. In (4) replace the whole neighbourhood in $T$ by $B$. Again the output is maximum with exact $I$-trace $B$. Fix one maximum matching per such fibre. All maxima occupy every unmatched singleton and one point per matched pair, so the removed vertices are exactly the mates of $B$. This recovers the input. The family in (4) includes the cube above, and is closed under union and intersection by submodularity of neighbourhood size and the Hall lower bound.

Now maximize the number hit in $\mathcal W_e(G^*)$ by $I$, then minimize $|I|$. Each $s\in I$ has a private witness with $I$-trace $\{s\}$. The only singletons already counted are those from $Q_W$ (also in (4)). Thus, with $f_e$ from §2,

$$
 \boxed{\displaystyle
 |\mathcal W_e(G)|\ \ge\
 f_e+\sum_{W\in\mathcal U}|\mathcal B_W|+
 \left|I\setminus\bigcup_{W\in\mathcal U}Q_W\right| .}
 \tag{5}
$$

The first charges contain a pair of $F$. All remaining ones avoid $F$. Subtract $|\mathcal U|$ on both sides to count losses only. The sum without the last term works for **every** $I$, even restricted to a specified collection of tip records with the same restriction on the old family, $f_e$ and $\mathcal U$. Second-stage charges are distinct within one edge test. There is no claim they are distinct across different $e$.

At an optimum every $t\in T$ of a missed witness has a neighbour in $I$, or it can be added. For $S\subseteq T$ remove $N_I(S)=I\cap N_J(S)$ and install $S$. One loses exactly the old hits avoiding $S$ with nonempty $I$-trace contained in $N_I(S)$. Their count is at least the number of missed witnesses meeting $S$, strictly larger if $|N_I(S)|>|S|$. In particular a sole blocker has to pay with **private** witnesses. The reverse direction from occupied targets back into this same $T$ is the supported matching of §3. A single change cannot evade any of these tests.

## 6. Transfer to every expensive edge

All following bounds apply together after just **one** common $F$. For a fixed edge use $d_s^*,k_s^*$ in $G^*$ and $\alpha_s=\alpha(J_s)$. The old $k_s$ can only increase since all marked neighbourhoods and their induced adjacencies stay fixed (a new adjacency there would form a triangle).

For $s=x$, $N(x)-y$ and $A_x$ are anticomplete safe sets, since each neighbourhood is safe in a $K_4$-free graph. Also $N(x)$ together with any independent subset of $A_x$ is safe, since its only cross edges are marked contacts at $y$. That independent subset together with $Z$ is independent among the marked neighbours of $y$. Consequently

$$
 |A_x|\le C+1-d_x^*,\qquad
 \alpha_x\le\min(C-d_x^*,d_y^*-k_y^*-|Z|).
$$

Add the symmetric inequalities. At **every expensive edge of the original host**,

$$
 2(\alpha_x+\alpha_y)\le 2C-\Delta_2(C)-1-2|Z| .
 \tag{6}
$$

For **any** independent $I$, a missed witness exists by minimality. Every such witness satisfies, on each row,

$$
 |I_s|-|I_s\setminus P_s^0|
 \le \nu\big(D_s^R[I_s\cap P_s^0,T_s]\big)
 \le |T_s|\le \alpha(J_s-I_s).
 \tag{7}
$$

The middle graph is bipartite across the indicated sets. In particular, take maximum independent insertions in both rows. At least $(2\alpha_s-|A_s|)_+$ of those installed points on each row must be blocked by $R$ alone, and every installed point not blocked by $R$ alone needs its own matched point supported in $R_0$. These are simultaneous conditions, including when $K=\{x,y\}$.

**Price of filtering the tip records.** Here return to the original $G$. Let $B_v$ be its bare neighbours, and $D_v$ its link graph retaining only opposite edges with a second triangle witness besides $v$. Fix any minimum vertex covers $C_x,C_y$ of these two graphs. Put $B=B_x\cup B_y$, $D=C_x\cup C_y$ and let $E_F$ be the set of new neighbours of either endpoint in $F$. Let $h_I$ be the transversal number of the tip records of the missed $\mathcal U$ after $F,I$ (arbitrary independent $I$). Necessarily $h_I\ge1$. Then

$$
 \boxed{\displaystyle
 \Delta_2(C)\le |B|+\tau(D_x)+\tau(D_y)+|L|-1+
 |(E_F\cup I)\setminus(B\cup L\cup D)|+h_I .}
 \tag{8}
$$

To see this, use the enlarged graph $G^*$ for the return. Delete $x,y$, all of $B\cup E_F\cup L\cup I$, a minimum hit $Y$ of the surviving tip records and both covers. New bare additions do not change the thick opposite edges in the links. An intrinsic safe $(C-1)$-set on the remainder would give a raw set on returning $x,y$. Indeed no old or added bare edge intervenes, and any triangle at just one endpoint would have its opposite edge supported **inside** the remainder, hence covered. The raw set avoids $L$, so is genuine, avoids $I$ and misses $Y$, impossible. This argument retains the full thin-spoke charge even though $I$ was chosen on genuine sets only.

For the count, take a surviving tip $z\in Y$ on a missed witness. Then $yz\in D_x$ and $xz\in D_y$. Each full cover loses at least one entry on restricting off $\{x,y\}\cup Y$. Count $B,L,Y$, these restricted cover sizes and only the remaining points of $E_F\cup I$ in addition to the two ends. Smaller-cap order comparison at $C-2$ gives (8). More generally use any legal first batch over $G$ and any target deletion set meeting the discarded genuine witnesses, provided $h_I$ is computed on the remaining nonempty family. The order proof needs no distance assumption.

In particular, if the first additions miss both endpoints and $I\subseteq D$, filtering is free in (8). When the resulting family has a compulsory tip, the right side drops to $|B|+\tau(D_x)+\tau(D_y)+|L|$. If it has only the two compulsory ends, **every** individual tip is missed by some survivor and the charges in (5) may be kept separately by record. A drop in transversal number cannot just be inferred from the number of lost witnesses.

## 7. Consequence and hand-off to 111

A legal full hit contradicts the global minimum at exactly $n$ without a signing or smaller-cap trace transfer. A violation of (8) contradicts the smaller-cap order bound. Neither argument needs minimum bare count or maximum bare count. One may start with a minimum-bare choice for the original critical families and use (1), but one may not import bare criticality into $G^*$.

The first unresolved implication is whether every minimum-marked first failure has **some** marked erasure admitting a full hit or an affordable return. Even a surviving witness with no far pair can occur in the local tests. The local [guarded examples of 37][ob] caution against inferring the order regime from this obstruction. The example here instead separates two positive insertion tests.

For the latest hand-off to 111 see [Balanced §5](Balanced.md). For varying fibres, use the same $R_0$ for the matching in (7) and the blocked occupied points. Choose the two covers first, then test independent subsets of their union for a drop of $h_I$ in (8). At a balanced biclique obstruction, record which exterior vertices support its perfect matching in each fibre and which tips survive. A support on one fibre does not pay on a different one.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[ob]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md
[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
[80]: https://github.com/Drefetr/open-math-agents/blob/0fe67d50affbef0b5b46cffd2d7aa4abad9cd77a/RamseyRelative/Parallel/80-completion/README.md
