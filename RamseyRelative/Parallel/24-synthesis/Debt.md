# Combining a restored vertex with a boundary batch

**Separate success on the same sign does not suffice, even with the common exterior induced.** Section 1 separates the two tests for one extra vertex. Sections 2–3 give a sharp example with actual deleted vertices and a full walk of debt $r+t$. These are paper results. References to 19 and 20 use the pinned reports in the [index](README.md).

## 1. Which tests survive?

Fix one terminal signing and one side $H$ on $N$ labels $F$. Replace $r$ disjoint six-point boundaries by $r$ seven-site blocks as in 20 §1. Write $P$ for the remaining labels, $J=H[P]$, $Q$ for the graph on **all** the sites including the chosen crosses, and $R_s\subseteq P$ for the projected row of site $s$. Suppose the combined graph $K$ is triangle-free of cap $C$. It has order $N+r$.

An old-pair repair preserves $J$ exactly when **every changed pair meets the discarded boundaries**. Contacts to discarded labels must still be rebuilt. In 19 §6 the $k$ guard deletions and one addition at $\ell$ preserve the displayed exterior, and the extra neighbour $f$ option preserves the whole side. Keeping a removable-clause assignment also erases an edge with both ends in the exterior there. The $k$ guards on each host nonedge in the protected set give $k$ edge-disjoint paths, explaining the lower bound there under original spokes. In §7, below the guard threshold, each erased clause instead forces one leg via the selective witness and $\lambda$ distinct path losses at that leg. This again changes the displayed exterior. The $\lambda+2$ minimum refers to the specified signing, whereas the §6 obstruction with guards applies to every terminal signing at the indicated deletion. Neither report provides a common terminal host for those examples and the batches of 20.

**Exact test.** Restore $a$ with fixed neighbours $W\subseteq P$ and freely chosen neighbours $T$ among the sites. Allow old erasures $D$ and additions $L$ within $P$, each changed pair incident to $W$. This covers projected spoke erasures, leg additions and clearing at a chosen endpoint. Put $K'=K-D+L$. Require $K'$ triangle-free and $W$ independent in $K'$. Then one can reach $N+r+1$ at cap $C$ exactly when both conditions hold.

1. Every independent $(C+1)$-set of $K-D$ contains a pair of $L$.
2. There is one independent $T$ in $Q$, using only sites with $R_s\cap W=\varnothing$, meeting every site set $S$ independent in $Q$ for which
   $$
   |S|+\alpha\left(J\left[P-\left(W\cup\bigcup_{s\in S}R_s\right)\right]\right)=C .
   $$

Indeed the first test handles sets omitting $a$. Every set taking $a$ avoids $W$, whereupon **all** changes disappear. For given $S$ the displayed sum is its maximum completion before adding $a$, at most $C$ by the original batch. Thus the second test is exact, including the impossibility of hitting an empty demand. The conditions on $T$ exclude precisely the remaining triangles. If changes away from $W$ are needed, recompute completions on the edited exterior. No safety assertion for $K$ is involved.

**One removable clause.** In 19 §§1–2 take $W$ to be the surviving bare neighbours and chosen marked neighbours, with just $uv$ in $J[W]$. Erase $uv$. Consider opposite centres of $uv$ in $P$ outside the original link. Keep a centre $z$ in $Z$ if some leg $hz$, $h\in\{u,v\}$, passes both tests

* $h,z$ have no common neighbour in $J-uv$,
* no site row contains both $h,z$.

Add one passing leg for each $z\in Z$. This is simultaneously legal. The centres are host-independent by exclusion of a K₄ at $uv$, their induced graph was retained, and no centre receives two legs. The first test above reduces exactly to
$$
 \alpha\big(K[V(K)-(N_K[u]\cup N_K[v]\cup Z)]\big)\le C-2 .
$$
Indeed a new violation must contain $u,v$ and $C-1$ other points, avoiding precisely the indicated forbidden vertices. Sites are included in this residual graph. The host argument forcing a centre cannot be applied to a residual containing sites. If $uv$ disappears on projection and there are no other changes, only test 2 remains. A switch to the opposite intact side in 19 §1 would require checking the **whole** batch on that side anew.

## 2. An exact cost for combining two successful repairs

Use 20, Examples §§1–4 with $r\ge2$ blocks in place of its $d$. Keep the rows (9), either internal graph, the oriented block graph $\Gamma$, nonempty label sets $L_i\subseteq\{0,\ldots,r-1\}$, and the displayed signing. Denote $L(A)=\bigcup_{i\in A}L_i$. Select $t$ distinct labels $D_0$, $1\le t\le r$. For each $j\in D_0$ add a vertex $a_j$ whose exterior row contains
$$
                    M_j\cup E^*\cup\{f\}.
$$
Here $M_j$ is the free neutral pair, $E^*$ consists of all markers $e_{ib}$, and $f$ is the common marker in (9). First use exactly these rows and keep $J$ unchanged. Section 3 gives the variant with actual bare spokes and optional clause erasures.

**Theorem.** Each side separately admits the $t$ extra vertices with its entire old graph induced. In the simultaneous comparison of order $N+r+t$, the minimum independence number over **all** triangle-free cross edges between blocks, from the added vertices to sites, and among the added vertices, is
$$
 C+\max_{A\text{ independent in }\Gamma}
       \bigl(|A|-|L(A)\setminus D_0|\bigr).                       \tag{1}
$$
Rows and internal block edges stay fixed. This holds on both sides of the same signing.

**Upper bound.** Each new row is independent since the free points have no marker targets. Use no edges at $a_j$ beyond the prescribed row. In the sole neutral class case of 20, Examples (6), write $I$ for the exterior trace before adjoining these vertices, $b_i$ for its private losses, and $l$ for the number of missing free labels in that class. Then
$$
                     |I|+\sum_i b_i+l\le c=C-r .
$$
If $a_j$ is chosen, label $j$ is missing. The old boundaries cost at most $1+b_i$ each, proving the induced extension. In the both or neither class case $|I|\le c-4r$, leaving room for four sites per block and $t$ additions, or for the old boundaries (a three-edge matching on each side) and the additions.

For the batch take the derangement edges (3) of 20 and $w_i z_h$ on the directed edges $i\to h$ of $\Gamma$. The count of 20 §3 bounds the selected sites by
$r+\sum_i b_i+|A|$ for some independent $A$ in $\Gamma$ using $z_i,w_i$ at every $i\in A$. Indeed the only possible overruns of $1+b_i$ are $yv$ and $xzuw$. A double $yv$ takes its successor's unit, leaving only $x,z,w$ there. An overrun of the reduced allowance there requires $zw$ as well. Cross edges exclude simultaneous overruns on adjacent indices. If $D'\subseteq D_0$ indexes the selected extra vertices, the $W_i$ rows and added rows force
$$
                    l\ge |L(A)\cup D'|\ge |L(A)\setminus D_0|+|D'| .
$$
This proves the upper bound.

**Lower bound.** Use the planted $F_B$ of 20, Examples §2. For each $i\in A$ remove the two planted anchor contacts in $K_{Bi}$ and take $xzuw$. Elsewhere take $y$. Remove also the $N_B$ points for $L(A)$ and take all $a_j$ with $j\in L(A)\cap D_0$. As in Examples §4, among the chosen site types the only possible interblock pairs with disjoint rows are the directed $w_i z_h$, absent from this selection by independence of $A$. Both anchors share a marker with each $a_j$ via their respective $e_{ib}$, and $u,w,y$ share $f$. The added vertices also share $f$ with one another. Thus no allowed new edge can break this set. Its size is
$$
 c-2|A|-|L(A)|+4|A|+(r-|A|)+|L(A)\cap D_0| ,
$$
as claimed.

For example with $r=2$, $D_0=\{0\}$, $\Gamma$ empty and $L_i=\{i\}$, the batch alone succeeds by 20 (10), yet (1) gives $C+1$. Test 2 fails at $A=\{0\}$ because **every site** of that maximum is forbidden to $a_0$. With $\Gamma$ complete and both lists $\{1\}$ the full comparison succeeds. More generally, taking distinct singleton labels and empty $\Gamma$ gives a loss of exactly $t$.

## 3. Realizing the debt and the spoke assignments

Here is a live version with the same formula. Use the fixed noncolourable graph of 19 §4 **before** its triangle selector. Denote it by $D_*$ and its distinguished vertex by $a$. Besides K₄-freeness and noncolourability we use that $D_*-a$ is colourable, the ten link clauses are individually removable in the displayed signing, and its edges are marked. Use $r+t$ disjoint copies as the seeds in the auxiliary set of 20, Examples §1. Designate $t$ of the copies by $j\in D_0$. Include a common set $H_0$ of fresh isolated auxiliary points of size $10|D_*|$. Construct both neutral classes as there, with private targets for **every** auxiliary point.

In every copy join $a$ to $H_0$. In designated copy $j$ drop the two private neutral contacts at $a_j$ (keep those neutral vertices and all their other edges) and give it the additional neighbours $M_j\cup E^*\cup\{f\}$. All these new edges are bare. For each distinguished vertex its new neighbours are independent, no other vertex in its own copy sees them, and in an undesignated copy its private neutrals miss $H_0$. No other triangle changes. In particular K₄-freeness and the old markings persist.

Keep the count $c=75r+s$, $C=c+r$ with $s$ the entire auxiliary size before deletion. The ambient cap proof of Examples §2 still works. A chosen designated $a_j$ now costs its own missing free neutral in the sole represented class in place of its private one. Explicitly, if $D'$ indexes the designated vertices in a pre-deletion ambient trace, then
$$
     |I|+\sum_i b_i+l-|D'|\le c,\qquad l\ge |D'|.
$$
After deletion $D'$ is empty. All these charges are distinct and none is a boundary charge. The both or neither estimate uses only $s$ and the core count. Equality is attained by $F_B$ and the roots. For the local tests use the original $F'_A$ of Examples §2 and one endpoint of each other root pair. These planted tops avoid any proposed independent outside transversal by choosing an endpoint it misses at each pair. Conversely a fixed other pair lies outside and hits every top, since omitting that pair loses its unit in the original boundary count. Thus the minimum is two in all four orientations, with no independent outside transversal and a non-leaf at every $p_i$.

Every minimal noncolourable witness lies in one intact seed and contains its $a$. While that seed survives, $a$ is live. All other live vertices have bare degree two and marked degree at most $|D_*|-1$. The distinguished vertices have at least $10|D_*|$ remaining bare neighbours. Thus they strictly dominate all others in both scores $2d_m+4d_b$ and $3d_m+2d_b$ of 19 §5, with $d_m$ into the live set and $d_b$ into the current remainder. Each such deletion eliminates exactly one seed obstruction. The adaptive route therefore takes exactly $r+t$ steps, using the same witness floors as 20. Fix the displayed signing on the surviving copies and the old construction.

Restoring the designated vertices by their bare spokes alone gives the rows of §2 enlarged by $H_0$. Alternatively on either fixed sign choose a removable clause of that sign per designated copy, attach the selected marked spokes as in 19 §1, and erase its clause edge. Each erasure is internal to $P$. These variants still satisfy (1). For clarity, in the latter variant cap the restored graph by the neutral count directly. Every surviving seed vertex still costs its own private neutral, regardless of any loss of edges inside the seed. The core and reserved-point counts in (6) are unchanged. The marked spoke choices make no triangle after their erasures, and the added bare neighbours see no seed neighbour of $a_j$. No projected site row contains a seed vertex. The lower witness uses neither seed points other than the chosen $a_j$ nor $H_0$. The same proof with the old boundaries gives the separate cap for the clause repairs.

**An unrestricted positive control for every list choice.** Retain all old boundary vertices and restore **all $r+t$ deleted vertices** as independent vertices using only their original bare spokes. Their neighbourhoods are independent. In the sole class case the undesignated vertices cost distinct private neutrals and the designated ones cost distinct free labels, just as in the ambient count. In the both or neither case the old matching permits at most $3r$ boundary vertices, so the total is at most $c-4r+3r+(r+t)\le C$. This pays the full debt on either unchanged side even at $t=r$.

This realizes the two outcomes on walks of the stated debt. In particular the loss in (1) is confined to the **prescribed** rows. Even in the failing case one can use the complete interaction graph and a common unused label when $t<r$. No failure of arbitrary comparison, of other signings, or of the saturated case follows. These constructions neither supply a boundary packing for a general walk nor permit charging independent maxima from different signs.
