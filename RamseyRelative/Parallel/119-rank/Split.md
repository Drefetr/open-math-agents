# Splitting the common witnesses between two endpoints

This extends [Payment](Payment.md) to nonuniversal contacts. Each witness can lose either spoke. The choice is made once for the whole output. There is an exact test for these edits with arbitrary marked or bare spokes, and in the bare case a test by two families of subsets of the witness set. A rank bound and a site table give simpler sufficient conditions for a repair. In §5 **every** witness can coexist with another $H$ tip and every split repairs.

The result is conditional. The proof does not show that a successful split exists at every first failure. It gives a necessary obstruction involving **the same witness in two possibly different tight selections**. All results here are paper proofs with a finite check of the site table and examples.

## 1. The two endpoints

Assume the hypotheses of [119](README.md) with $\beta(X)=|X|$, including the original cap, and use $q=C-4$, $H'=H-\{p\}$. First $r+g\le q$ by 119 §2. If this is strict we have the rank loss. Otherwise fix any one guard covering $X$, with any allowed extension into $W_0$, and any one safety-projecting thinning in 119 §1. Perform its usual $H,B$ completion and install the fifteen sites. Denote this whole graph by $K$ to distinguish it from the shared tips $J$.

If $K$ violates, every violation contains $p$, all of a maximum of $U$, an $r$-set on $W_0$, and exactly four sites. Indeed 119 §1 forces the four sites and $p$, and the residual has $q$ points in the two domains of ranks summing to $q$. In particular $S(K)=C+1$. By [Tight §1](Tight.md) choose a point $b\in B$ in every ambient maximum of $U$. This uses the bipartite bare graph and $g>|H'|$, and requires no common maximum on $W_0$.

Put $Z=N_K(p)\cap N_K(b)$. The site masks of $p,b$ are disjoint. The completion adds no such witness by independence of the two shores. In the original graph $p$ misses $N(u)$ by bareness of $up$, and $W_0$ misses $b$. Hence $Z\subseteq X-N_G(u)$. All tests below use this fixed $K$ until specified otherwise.

For $S\subseteq Z$ erase $pz$ for $z\in S$ and $bz$ for $z\in Z-S$. Put in $pb$ if absent. Call the result $K_S$. No common neighbour of $p,b$ survives, so $pb$ is bare. No triangle is created and no site edge is edited. Recompute all marks. The new graph is $K_4$-free of order $n$, and has strictly fewer marks than the host since already $K$ lost $yv$. In particular this edit is legal even if $Z$ contains edges or if $pb$ was itself marked.

## 2. An exact test and a simultaneous choice

Let $\mathcal T$ consist of all $C$-sets outside $\{p,b\}$ safe with the **ambient marks of $K$**. The maximum there is at most $C$ since every violation needs both endpoints. At first-failure order the intrinsic rank off the two endpoints is also at least $C$, even after removing any two more labels. Indeed $n-4>M(C-1)$ by the four-point gain of [111 §2](../111-synthesis/Bridge.md). This last observation uses smaller-cap comparison for order only.

**Exact test.** The split repairs if and only if for every $T\in\mathcal T$, both $T+p$ and $T+b$ are unsafe in $K_S$. Here $T+e$ denotes $T\cup\{e\}$. A violation uses at most one endpoint because $pb$ is bare. Outside the endpoints its selection is safe in $K$ since no edge there was erased and no mark was gained. Thus it must use exactly one endpoint and exactly $C$ other points. This proves both directions. In using the test, a newly bare edge even inside $T$ is a valid obstruction.

For an endpoint $e$ and $T\in\mathcal T$, record all singleton or pair subsets $D'$ of $T$ such that $\{e\}\cup D'$ is a bare edge or triangle of $K$. There is at least one, as $T+e$ misses the opposite compulsory endpoint. Call this list $\mathcal L_e(T)$. If $e$ keeps spokes to all points of $D'\cap Z$, the obstruction persists. In particular a record disjoint from $Z$ permanently blocks that extension.

It therefore suffices to partition $Z=R_p\dot\cup R_b$ so that for each $e,T$ some record has $D'\cap Z\subseteq R_e$. Retain the spokes to $R_e$ at $e$. This is a single choice across all $T$. With marked spokes it can be conservative because a lost mark can itself block an extension.

**Bare case.** If every $pz,bz$ for $z\in Z$ is bare in $K$, then the partition test is exact. No old triangle is lost, and the only switchable records are singleton witnesses. For each endpoint discard the lists containing a permanent obstruction and keep the sets $T\cap Z$ for the remaining lists. Each such set must meet $R_e$. Thus the entire decision is a pair of hitting problems with disjoint chosen sets. Equivalently, if $x_z$ is true for a retained $pz$, the $p$ sets give positive clauses and the $b$ sets negative clauses. This remains valid if the different $T$ have unrelated exterior parts.

One useful joint criterion, also valid for marked spokes, is to discard lists with a permanent obstruction and pick in each remaining list one record whose intersection with $Z$ is a singleton. If these singleton representatives can be made distinct across the two families, their required colours are consistent. It suffices to use Hall's condition on the available singleton representatives after removing duplicate requirements. This is only a sufficient test.

## 3. A necessary two-sided obstruction

For $e=p,b$ let $\mathcal B_e$ consist of the inclusion-minimal sets of witnesses whose spokes are erased at $e$ in a split admitting a violation through $e$. Spokes at the opposite endpoint are then determined. No member is empty. With no erasure at $e$, a selection containing $e$ but missing the other endpoint could only lose marks relative to $K$ on its own vertices, so it cannot violate.

For each $D'\in\mathcal B_e$ one violating $T+e$ contains **all** of $D'$. If $z\in D'$ were absent, restore $ez$ and instead erase the spoke at the other endpoint to $z$. This latter deletion has both endpoints outside $T+e$, so it cannot destroy the mark of any selected edge. The restored spoke is not selected and cannot create a selected triangle. This contradicts minimality of $D'$. The argument takes place between two completed splits, with $pb$ bare in both.

If every split fails, some $D_p\in\mathcal B_p$ and $D_b\in\mathcal B_b$ must intersect. Otherwise retain at $p$ all spokes in the union of the $p$ lists and at $b$ all those in the union of the $b$ lists and divide the rest arbitrarily. Neither erased set can contain a minimal bad set. This argument does not assume that a bad set remains bad after more erasures.

Consequently some **single** $z\in Z$ belongs to two $C$-sets $T_p,T_b\in\mathcal T$, respectively extendible through $p$ and $b$ in possibly different splits. This is a necessary condition for survival at global minimum marks. The two sets need not coincide. In fact an unsatisfiable subfamily of the bare-case clauses can be pruned to have every remaining witness occurring on both sides, by repeatedly satisfying and deleting clauses with a pure literal. In the resulting nonempty core there must also be a subfamily of more clauses than distinct witnesses appearing in them. Otherwise Hall's theorem gives a distinct representative for every clause, which can be coloured to satisfy that clause. Here duplicate clauses with the same sign count once.

### Which exterior hits are possible?

For either $T_e$ write $E=T_e\cap D$ and $k=C-|E|$. Encode hits on $A,B-\{b\},H',Q$ by weights $1,2,4,8$. These hits are measured **before** adding $e$. The allowed lists below are necessary only.

| Guard containing the shared $z$ | Through $p$ | Through $b$ |
|---|---|---|
| $S_6$ | 4, 5, 7, 12, 13 | 2, 3, 7, 8, 9, 10, 11 |
| $S_0$ | 4, 5, 7, 12, 13, 14 | 2, 3, 7, 8, 9, 10, 11, 12, 14 |
| $S_{12}$ | 4, 5, 12, 13, 14 | 3, 8, 9, 10, 11, 12, 14 |

**Proof.** The exterior $E$ projects to original intrinsic safety since it is selected in $K$, not merely in a split. With $Q$ missed and $H'$ missed it takes $6-[A]-[B]$ roots, with brackets denoting hits. With $Q$ missed and $H'$ hit it takes at least $\min(4,5-[A]-[B])$ since $p$ is absent. With $Q$ hit it takes $4-[H']$. These are the returns of Bare §2. Denote this number by $j$. Then $k\ge j$ by the input cap. The site list avoids all hit masks, the mask of the shared witness, and the group of $e$. The maximum compatible size is at most $j$ in all 96 cases. Equality occurs exactly at the entries in the table, so $k=j$ and the indicated root return attains the original cap. The exhaustive calculation in §5 runs through every subset of the fifteen sites. When $J$ is missed, entry 4 on the $p$ side also disappears since both extra roots then return with the three permanent roots.

In particular each surviving assignment needs one witness that can occur on the $p$ side with another $H$ tip and with at least one of $A,Q,J$, **and** on the $b$ side with at least one of $B-\{b\},Q$. Thus a repair follows if each witness separately has at least one of these three properties in $K$.

* it has bare edges to all of $H'$,
* it has bare edges to all of $A\cup Q\cup J$,
* it has bare edges to all of $(B-\{b\})\cup Q$.

The alternatives may differ from point to point. More generally, to rule out a row one can exclude any required hit by bare edges to that class or a required pair of hits by incompatibility. If no witness has surviving rows on both sides, a constructive split erases at $p$ for points with no $p$ row and at $b$ for the others. Every violation would have to select a witness whose spoke was erased at the selected endpoint.

## 4. Paying by the original ranks

Here are tests for the case where another $H$ tip can coexist with $z$. In $K$ let $N_0(z)$ be the bare neighbours, and set
$$
 P=(A\cup Q\cup X\cup U)-\{b\},\qquad
 P_z=P-N_0(z).
$$
Every $T\in\mathcal T$ containing $z$ uses at most $r$ points on $W_0$, at most $|P_z|$ elsewhere in the exterior and at most six sites. Thus
$$
 |P_z|+2<g\quad\Longrightarrow\quad
 \text{no such }T\text{ through }z .
 \tag{1}
$$
This uses $C=r+g+4$ at the original ranks. If (1) holds for all witnesses, **every split repairs**. In particular, one can tolerate up to $g-3-|A\cup Q\cup X|$ available points of $U-\{b\}$ at each $z$, without charging a single conflict on the other classes. The actual bound can be stronger when some of these classes are blocked too.

**Sharper split thresholds.** For the $p$ rows $k_i\le4$ since $H'$ is hit. For the $b$ rows $k_i\le5$ since at least one of $B-\{b\},Q$ is hit. Consequently a common witness in §3 must satisfy
$
 |P_z|\ge g .
$
If every witness has $|P_z|\le g-1$, erase all the $p$ spokes. A violation through $p$ would require at least $C-4-r=g$ available points, and no erasure was made at $b$. If every witness has $|P_z|\le g-2$, **every split repairs**, since even the $b$ rows need $C-5-r=g-1$ points. This strengthens (1) for repairs while (1) excludes even unrelated $C$-sets through $z$.

For a listed hit pattern $i$, restrict $P_z$ to $P_{zi}$ by removing the classes declared missed. Put $k_i=j$ from §3. For survival it is necessary that
$$
 \rho(W_0-N_0(z))+\rho(P_{zi}\cap U)
 +\rho(P_{zi}-U)+k_i\ \ge\ C .
 \tag{2}
$$
All three ranks here use the original ambient marks, as the $T$ part projects. One may use upper bounds on them. In particular $\rho(P_{zi}\cap U)\le g-1$ because $b$ is compulsory. One can further remove points whose guard masks meet a proposed site list, testing every compatible list of size $k_i$. These bounds can be used independently on the two sides. They do not require a shared maximizing selection. Failure of (2) just deletes the indicated possibility, whereas passing it need not realize a selection.

## 5. Nonuniversal family and verification

Modify [Obstruction](Obstruction.md) for arbitrary $m\ge10,t\ge0$. Take three distinct special $H_0$ points $h_i$ from the nine outside the bare matching. For $i=0,1,2$ replace the bare edge $Z_i h_i$ by the two-edge path $Z_i d_i h_i$ with a fresh degree-two point $d_i$. Keep $A,B$ minimal and place the three new points at guard 0. They see no old point of that class. Each new edge is bare because its two old endpoints now miss one another. No triangle is created or lost. The row prices and both supported paths are unchanged. None of the new points sees a root.

The original bare matching extends using $d_i h_i$, leaving six spare $H_0$ points. The cap proof of Obstruction §4 still works, including the case with $H_0$ absent, which needs at most three spare units. The same attaining set still works. The parameters become
$$
 n=216+3m+5t,\quad C=125+2m+2t,\quad
 r=72+2t,\quad g=g_*=2m+49,\quad |X|=\beta(X)=39.
$$
Indeed $d_i$ sees $U$, the former $X$ points retain contacts to $U$, and every $H,B$ pair still has at least two of the original three witnesses. The unmodified fifteen-site construction still violates. For each $b\in B$, the common neighbours with $p$ are exactly the three $Z_i$. Each $Z_i$ can coexist with $h_i$, and their two-edge path through $d_i$ prevents the missing edge from being filled as a bare edge in Payment §2. Both spokes of that path are immune to link thinning. This example tests the new spoke choice, without asserting a first failure or excluding other repairs.

Nevertheless $P_{Z_i}$ contains at most $m+4+39+1=m+44$ vertices, since the only available point of $U$ is $h_i$. Thus $|P_{Z_i}|+2\le m+46<2m+49=g$. By (1) every one of the eight splits works. The four original exceptional sites with $U$ and a top of $W_0$ still attain $C$ after dropping $p$ from the old violation. All edited edges were or become bare, so the mark count is that of the original fifteen-site output. The comparison with the input is strict.

### Replay

Run [split.py](split.py) with Python 3.10 or later from this directory. It first runs the construction checks in [obstruction.py](obstruction.py). It enumerates every independent subset of the 15-site graph by checking all $2^{15}$ masks. For each guard mask, endpoint and hit pattern it takes the largest subset disjoint from the banned masks and checks the inequality of §3. The graph checks include the original prices, clique exclusion, bare constraints, support, the original violating selection, and all eight splits with recomputed marks and attaining sets. The upper cap bounds are the paper proofs above.

~~~text
python -B split.py
order 243 prices 10 9 9
W0 108 X = beta 36 r 72 g = g_star 69 cap 145
protected edges 182 legal cross pairs 0 witness size 146
marks 1430 to 1142
mask 64 p [4, 5, 7, 12, 13] b [2, 3, 7, 8, 9, 10, 11]
mask 9 p [4, 5, 7, 12, 13, 14] b [2, 3, 7, 8, 9, 10, 11, 12, 14]
mask 20480 p [4, 5, 12, 13, 14] b [3, 8, 9, 10, 11, 12, 14]
modified order 246 cap 145 C-set bounds 131 131 131
splits 8 marks 1430 to 1142 attained 145

python -B split.py 12 60
order 549 prices 10 9 9
W0 408 X = beta 36 r 192 g = g_star 73 cap 269
protected edges 182 legal cross pairs 0 witness size 270
marks 1442 to 1142
mask 64 p [4, 5, 7, 12, 13] b [2, 3, 7, 8, 9, 10, 11]
mask 9 p [4, 5, 7, 12, 13, 14] b [2, 3, 7, 8, 9, 10, 11, 12, 14]
mask 20480 p [4, 5, 12, 13, 14] b [3, 8, 9, 10, 11, 12, 14]
modified order 552 cap 269 C-set bounds 253 253 253
splits 8 marks 1442 to 1142 attained 269
~~~

## 6. Remaining case

At first-failure order with globally minimum marks, (1) of [Payment](Payment.md) still applies. In addition, **for each fixed full guard, thinning and compulsory $b$** some $z$ must pass both sides of §3 and the rank tests in §4. The exact test in §2 must reject every split. A witness allowing just one endpoint to cause trouble no longer suffices. I do not know how to rule out simultaneous two-sided obstructions for every choice of guard and compulsory endpoint. The general strict loss or repair beyond these tests remains open.

[Arms §§3–5](Arms.md) further restricts the two selections by testing their joint edge requirements against independent choices on triangle components and bare additions, with two additional selections forced by first-failure order.
