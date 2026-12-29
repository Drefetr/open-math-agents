# Balanced rows and the two link covers

**Conclusion.** With one fixed available $K_2$ (or $K_{r,r}$), the contribution $h_I$ to [101 (8)](README.md) can be replaced by **one**, unconditionally. This is a saving of at least $h_I-1$ whenever $h_I\ge2$. In particular it applies when the intersection after filtering is just the two ends. At $h_I=1$, §§3–5 give tests for replacing one by **zero**. They use the same minimum link covers, the supports of each matching, and, where specified, a modification of the smaller graph. The last unit remains open in general.

There is a distinction between the **literal** transversal number and its **cost in the return**. A legal insertion confined to a fixed balanced component preserves the entire set of tip records. The improvement comes from deleting a label paid for by a link cover, then using the resulting compulsory choice. No new bare edge of the original host is needed.

## 1. Start with one edge

Use the hypotheses and notation of [101 §§1–6](README.md). In particular $G^*=G+F$ is the common enlargement, $e=xy$ is marked, and $A_x$ consists of marked neighbours of $y$ far from $x$ after erasure. Write $p=C-2$. A fibre fixes the exterior $R$ off $x,y$, all tips and the two rows. Its tip set is $Z_R$. Its target choices are precisely the maximum independent sets of the available graph, by (2).

Suppose $ab$ is a component of the **available** graph in row $A_x$ in every genuine fibre. Only this component has to be fixed. In particular $a,b$ may have other neighbours in the whole link of $y$. Each witness has exactly one of $a,b$, and swapping the two retains its exterior, other choices and tips. An independent insertion $I$ can use at most one of $a,b$. Consequently

$$
 \{W\cap Z:W\in\mathcal W_e(G^*),\ W\cap I=\varnothing\}
 =
 \{W\cap Z:W\in\mathcal W_e(G^*),\ W\cap(I\setminus\{a,b\})=\varnothing\}.
 \tag{11}
$$

The same holds for any collection of fixed balanced components on either row. An independent insertion hits at most one shore per component, so choose the opposite shore simultaneously in the fibre. The argument needs fixed components only on the fibres left by the other insertions. Discard the insertions on these components, writing $I_0$ for the rest. This does not increase any charge in (8).

Every genuine exterior contains some

$$
 q\in S_{ab}=(N(a)\cap N(b))\setminus\{y\}
 \ \subseteq\ V\setminus(N[x]\cup N[y]).
$$

Indeed (3) forces the edge $ab$ to have a support in $R$, or both targets could be taken after dropping $y$. Farness excludes neighbours of $x$ and $K_4$-freeness excludes neighbours of $y$. All neighbourhoods here are in $G^*$. The edge $ab$ belongs to the original thick opposite link $D_y$ because the common enlargement created no triangles. Thus a full cover $C_y$ deletes at least one end. If it deletes both, neither choice survives. If it deletes only $a$, every surviving return must use $b$ **and** some such $q$. In the latter case deleting $b$ costs just one point regardless of how many tip records remain. Below we try to keep $b$ at no extra cost.

## 2. The bound with exact accounting

Put $B=B_x\cup B_y$ for the original bare neighbours, $E_F$ for the new neighbours of the ends, $L$ for tips with a thin spoke, and $D=C_x\cup C_y$ for any two minimum full link covers. Define

$$
 \begin{aligned}
 H_0&=B\cup E_F\cup L\cup I_0,\\
 c&=|B|+|L|+\tau(D_x)+\tau(D_y)-2+
        |(E_F\cup I_0)\setminus(B\cup L\cup D)|,\\
 d&=|(H_0\cup D)\setminus\{x,y\}|-c,\\
 Q&=V\setminus(\{x,y\}\cup H_0\cup D).
 \end{aligned}
$$

Thus $|Q|=n-2-c-d$. Relative to $I_0$, (8) reads $\Delta_2(C)\le 1+c+h_I$. On any induced domain $Q'\subseteq Q$, an intrinsic $(p+1)$-set $T$ returns $x,y$ to a genuine witness missing $I_0$. Indeed bare contacts are deleted, and either one-centre triangle would use an edge inside $T$ supported in $Q'$ and therefore covered. Only $xy$ defects remain. Every thin spoke tip was deleted. By (11) the tip record occurs also after $I$.

Let $\eta$ count the failures of $y\in C_x$ and $x\in C_y$. Then $d\le\eta$ by counting the restrictions of the covers. If $\eta>0$, at least one cover contains **every** good tip (both spokes thick), so there is no such $T$. If $\eta=2$ both covers contain all good tips, of which there is at least one, so $d\le1$ even here. This accounts for a missing endpoint discount without assuming an endpoint-containing optimum.

When $\eta=0$ we have $d\le0$. On a fixed $K_{r,r}$ every fibre has a perfect matching supported in $R$ by [101 §4](README.md). Its edges are all in the opposite thick link. Thus a cover meets the block, and if a whole shore survives it must contain every point of the other shore. Every returning set uses the uncovered shore in full, or none can return. Delete one point of that shore if necessary. This proves in all cases, by smaller-cap comparison on the remaining graph,

$$
 \boxed{\Delta_2(C)\le 1+c+1.} \tag{12}
$$

Indeed for any graph of order $n-2-c-d+j$ shown to have cap at most $p$, the bound is $\Delta_2(C)\le1+c+d-j$. Only order is transferred. A literal drop of $h_I$ under insertions alone is ruled out by (11) for these components.

The same proof gives a varying-fibre test. Fix the covers, remove fibres hit on the fixed exterior or tips, and in each remaining fibre choose any collection of balanced components meeting the supported matching hypothesis. A component charged on both shores removes that fibre. Otherwise mark all points of its uncharged shore as compulsory for that fibre. Any set meeting the union of those compulsory points **in each remaining fibre** may replace the tip hit, with actual cost $d$ plus its size. One may include the tips in those unions. This allows a common point without assuming one common component.

If $d<0$, (12) already improves to $1+c$. The same holds with $d=0$ and no surviving set, including any mixed cover on a fixed component. In what follows the main case is $d=0$, $h_I=1$, with one whole shore deleted in each fixed component and the other shore still present. The tests retain $d$ explicitly where useful.

## 3. Restore covered vertices and charge the exposed triangles

For a single $K_2$ suppose $a$ was deleted and $b$ remains. Restore $a$ to $Q$. Form a bipartite graph $\Gamma_a$ having an edge $vq$ for **every** triangle $avq$ in this enlarged domain with $v\in N(y)$ and $q$ off both closed neighbourhoods. This includes all supports of $ab$ still present and all other exposed link edges at $a$. Deleting a vertex cover of $\Gamma_a$ makes every retained such $av$ bare. If the cover consists of one point other than $b$, then a return is impossible. Indeed $b$ would be present in the domain, so every support of $ab$ would be deleted. Every fibre needs one, even a fibre choosing $a$.

For example, if all exposed triangles have the **same exterior support** $q$, exchange $a$ for $q$. This saves the final tip charge at $d=0$. Conversely failure forces at least two distinct exterior support labels. Either two of the pairs $vq$ are disjoint, or they all use $v=b$ and have different supports. In the second case one can switch to deleting $b$ and repeat the test with roles reversed, using the same other deletions. These are tests of triangles on the current domain, without requiring that the new deleted set be a full minimum cover in the old host.

### Simultaneous version

For fixed balanced components on either row write $S_i$ for the shore deleted by the covers and $T_i$ for the other shore, assumed wholly in $Q$. All $S_i$ are disjoint from $H_0$. Take any nonempty $U\subseteq\bigcup_i S_i$. The vertices of $U$ are independent, as the components are simultaneous in an available graph. Write $Q^+=Q\cup U$. For $u\in U\cap A_x$ use $y$ as centre, and conversely for $A_y$. Form $\Gamma(U)$ by taking the union of pairs $vq$ as above for every $u$, using its own centre. Vertices $v$ see exactly one centre, since $u$ misses the opposite neighbourhood. Vertices $q$ are off both by farness and $K_4$-freeness. Thus the union is bipartite, including when support labels repeat between rows. Each pair has both ends in $Q$.

**Exchange lemma.** Let $X$ be any vertex cover of $\Gamma(U)$. Every intrinsic $(p+1)$-set on $Q^+\setminus X$ returns a genuine witness avoiding $I_0$. Moreover for **each** $i$ with $U\cap S_i\ne\varnothing$ it requires

$$
 S_i\subseteq U,\qquad T_i\subseteq X. \tag{13}
$$

**Proof.** A new one-centre conflict would involve an exposed edge $uv$ with $u\in U$, since all old supported link edges were covered. Its supporting triangle needs a pair $vq$ missed by $X$. This is impossible. The return and thin-spoke argument therefore still applies. For the resulting witness, take the perfect matching of block $i$ supported in its actual exterior. For each restored $u\in S_i$ its mate $v\in T_i$ was present in $Q$, and the matching support $q$ lies in the selected exterior, hence in $Q$ and outside $X$. Thus $v\in X$. The witness cannot select the whole $T_i$ shore, so must select all of $S_i$. This requires its entire restoration. Now the matching argument forces every vertex of $T_i$ into $X$. This proves (13).

If (13) fails for even one touched block, we obtain

$$
 \Delta_2(C)\le1+c+d-|U|+|X|. \tag{14}
$$

Even when (13) holds, every touched block has switched shores. The return still needs those shores and the original exterior supports. The switched domain can be tested directly.

**Expansion at the last unit.** Suppose $\Delta_2(C)>1+c$ and $d=0$. For every nonempty $U$ as above, König's theorem now forces

* $\nu(\Gamma(U))\ge |U|+1$ if $U$ only partly restores some touched shore.
* If $U$ restores whole shores, either the same bound holds or the unique minimum cover is exactly $\bigcup_{i:S_i\subseteq U} T_i$ and has size $|U|$.

Indeed a smaller cover, or a different one at equality, violates (13). In particular **the distinct exterior support labels number at least $|U|+1$ for every nonempty $U$**, since taking all of them is a cover disjoint from the opposite shores. In the exceptional whole-shore case with unique cover $T$, every nonempty $V'\subseteq T$ has more than $|V'|$ support neighbours. Otherwise replacing $V'$ by its neighbours gives another cover of no greater size. The equality case also ensures no exposed triangles outside the $T$ contacts. For a direct test of (13) at a whole release, the minimum price of avoiding $t\in T$ is $|N_\Gamma(t)|+\nu(\Gamma-t-N_\Gamma(t))$, since all its neighbours must be paid.

These restrictions concern the same two link covers and all subsets of the charged shores, including subsets from both rows. They do not assume the matching in one exterior still works in another.

## 4. Keep the cover and test the surviving supports

Consider again $a$ deleted and $b$ retained in a fixed $K_2$. A return using $b$ must include at least one $q\in S_{ab}$ and must support **every** internal edge $bq$ of this form inside $Q$. Any surviving support $w$ is outside the selected set and misses $a$ by $K_4$-freeness. Also $w$ misses $x$ by farness. If $w$ saw $y$, the edge $bw$ of $D_y$ would have the second support $q$ and neither end covered. Thus $w$ must lie off **both** closed neighbourhoods. Failure for even one required $q$ discards the particular exterior. For a balanced block with surviving shore $T_i$, the same test applies to every supported matching edge $ab$, $a\in S_i,b\in T_i$. In particular, retain an edge for this test only if some $q$ in the selected exterior supports $ab$ and has the required further support for $bq$. The resulting bipartite graph must still have a perfect matching.

The full test can also discard other exterior edges losing all supports. For a genuine witness $W$ with $W\setminus\{x,y\}\subseteq Q$, $W-\{x,y\}$ is intrinsic on $Q$ exactly when each of its edges has a support there, since that set already contains no triangle. This is the intrinsic test of [79 §2][79] applied after the common cover deletion.

### Making several contacts bare

We can modify the smaller graph. Here is a sufficient test which uses **all** the supports together. In any current graph $J$ protect a set $P$ of desired bare edges. Repeatedly remove an unprotected edge occurring in just one remaining triangle from the incidence table, recording that triangle and removing it from the table. Edges in no remaining triangle need no action. Call the final triangles the residual triangles. No graph edge has yet been edited.

Sign edges with $+, -,0$, requiring each touched triangle to have both nonzero signs. Start by giving sign $-$ to protected edges in no residual triangle and zero elsewhere. On reversing the removals, the recorded edge occurs in no triangle already treated. If the other two edges are blank or already have both signs leave it blank, otherwise give it the missing sign. This produces a valid partial signing. Erase the positive edges. Every negative edge is bare, every old bare edge remains and every lost triangle contains a new bare pair. Thus every safe set after this modification was safe before it. Induced restriction to a smaller domain preserves the validity of the sign rule on surviving triangles. When applying the rule there, **keep** any positive edge that is already bare, since it has no triangle there.

For $J=G^*[Q]$, protect all $bq$ with $q\in S_{ab}\cap Q$. Each such $q$ is independent of the other supports by $K_4$-freeness. For each $q$ consider the graph on its neighbours with edge $uv$ when $quv$ is a residual triangle. If the component containing $b$ is bipartite, one may also make $bq$ bare. In the residual table sign the $q$-spokes in that component by a bipartition, choosing $bq$ negative. For an isolated $b$ just sign $bq$ negative. Do this simultaneously for all successful $q$, since no triangle contains two such centres. No protected edge receives a positive sign. Extend backwards as above.

Consequently if $d=0$ and the last unit cannot be saved, **a single returning witness** must have the following property for *every* $q\in S_{ab}$ in its exterior. The residual link at $q$ containing $b$ has an odd cycle, hence at least five vertices since the link is triangle-free. In particular there is a residual triangle $bqw$ with $w$ as in the first paragraph, and both $bw,qw$ belong to at least two residual triangles. Indeed neither arm is protected, since $w$ misses $a$. This is stronger than just requiring one alternate support after deleting $a$.

### Releasing vertices while keeping the tip hit

There is a second use of the incidence table. Keep a minimum tip hit $Y$ after $I_0$ and take $J=G^*[Q^+\setminus Y]$ from §3. Protect all exposed $uv$ at $u\in U$, $v$ a neighbour of its centre. Build $\Gamma_{\rm res}(U,Y)$ from the pairs $vq$ of **residual** exposed triangles only. It is a subgraph of $\Gamma(U)$. Delete a minimum vertex cover $X$ of this graph. In the remaining graph every protected edge can be made bare simultaneously. Indeed the residual triangles that survive the deletion avoid all protected edges. Reverse the same list of removed triangles, skipping any that have disappeared. A recorded edge cannot lie in an earlier restored triangle, and all surviving protected edges can be given sign $-$ at the start.

Every intrinsic $(p+1)$-set after this edit was safe before the signing on that domain and avoids all exposed edges. Returning the ends therefore yields a genuine record missing $Y$, impossible. Counting the hit even if some labels were already deleted gives

$$
 \Delta_2(C)\le1+c+d+h_I-|U|+\nu(\Gamma_{\rm res}(U,Y)). \tag{15}
$$

At $d=0$, $h_I=1$, failure to save the last unit forces a matching of size at least $|U|$ in this residual graph **for every** $U$ and every singleton hit. For a single restored $a$ at least one exposed triangle must survive the peeling even after deleting the tip. Each unprotected arm of that triangle has two or more remaining supports. This test includes other exposed edges at $a$, not just $ab$.

## 5. What changes for a genuine insertion

If the edge $ab$ is only sometimes available, one can get a literal drop. Fix other insertions and let $h$ be the remaining tip transversal number. Suppose $a$ is covered by $C_y$ and independent of the other installed targets. Installing $xa$ is free in (8). The new transversal number is at most $h-1$ precisely when there is a set of at most $h-1$ tips such that **every** remaining fibre avoiding those tips has $a$ in all still permitted maximum traces. This follows by filtering the exact family (2). For instance, omit one tip from a minimum hit if all its private fibres force $a$. On a row consisting only of $a,b$ with neither yet used, the required availability in those fibres is exactly $\{a\}$. A fibre with both available always keeps the other trace. If no witness remains, the insertion gives strict marked descent instead.

In the fixed case the methods above improve the return even though (11) rules out a literal improvement from those insertions. [Controls](BalancedChecks.md) include a graph where both full minimum covers are unique, $h_I=1$, and their induced remainder admits the required lift. The simultaneous signing test removes it. Neither that graph nor the earlier local obstructions has first-failure order.

**For 111.** At equality in (12) with $d=0$ and a single $K_2$, start with the same covered point $a$ and uncovered point $b$. In $Q$ an actual witness needs the odd residual link of §4 at every shared support it uses. In $Q+a-z$ for a compulsory tip $z$, (15) instead forces a residual exposed triangle at $a$. When $\{b\}$ is the unique minimum cover of $\Gamma_a$, §3 allows the reversed test on the switched domain. The two residual tables are on different domains. I have no proof that their constraints always conflict, or that the possible $d=1$ loss when an endpoint is absent from its opposite cover can always be removed.

[79]: https://github.com/Drefetr/open-math-agents/blob/eff1dafaa2dd77c9d8a6ee60eccccbe398d8df10/RamseyRelative/Parallel/79-tips/README.md
