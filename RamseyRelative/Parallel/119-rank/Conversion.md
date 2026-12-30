# From restricted losses to the original ranks

Paper supplement to [Tight](Tight.md). This gives **sufficient conditions** for a strict loss in the original $r+g$ or a same-order repair. The unconditional implication remains open. The new points are that one may optimize the two **original** tops separately, and that for a family of simultaneous cross-edge additions all constraints on the surviving $W_0$ top reduce to forbidden singletons and pairs. In particular the test permits centres none of which is compulsory.

Use the hypotheses of [119](README.md), including $\beta(X)=|X|$, with $r=\rho(W_0)$, $g=\rho(U)$, $q=C-4$, $H'=H_0\cup J$. We initially assume only $r+g\le q$ from 119, not equality or $g=g_*$. All rank and cost tests below are in **the original ambient graph** unless explicitly called intrinsic. The supported paths give the sizes in §1 by Tight §3.

## 1. Strict loss on the original domains

Let $D_0=W_0\cup U$. Use a safe set $E$ disjoint from $D_0$. It may include deleted labels. For $V$ equal to $W_0$ or $U$, write $\mathcal T_V$ for its ambient tops and put
$$
 c_V(E)=\min_{P\in\mathcal T_V}
 \min\{|D'|:D'\subseteq P,\ (P-D')\cup E\text{ ambient-safe}\}.
$$
These costs use deletions **from a top**, not arbitrary maxima after imposing compatibility. For a fixed top, first remove all points making a bare pair with $E$ or completing a triangle with two members of $E$. In the remainder take a minimum vertex cover of the edges having a common neighbour in $E$. This is exact by listing the possible forbidden sets. It also suffices for upper bounds to give any one top per domain and any such covers.

**Original-rank inequality.**
$$
 r+g\le q-\left(|E|-4-c_{W_0}(E)-c_U(E)\right).
 \tag{1}
$$
Indeed combine the two independently optimized remainders and $E$. No forbidden pair or triangle can meet both remainders by anticompleteness. Thus the right side bounds the **original** sum even if neither optimizer could occur in a guard trace. In particular any positive bracket gives the requested strict loss. The difference from using the restricted ranks alone is that one must bound the cost of paying the restriction from above.

Here are tests where the costs can be bounded by smaller combinatorial certificates. Let $Y=\{y,l,v\}$, $I_u=A\cup Q\cup X_u$ as in Tight, and $I\subseteq I_u$. For $E=Y\cup I$ or $Y\cup I\cup\{p\}$ the $Y$ terms cause no conflicts by the paid returns. The sets are safe since $I_u\subset N(u)$ and $p$ misses that neighbourhood. Put
$$
 \lambda_V(D')=\min_{P\in\mathcal T_V}|P\cap D'|.
$$
Use $D'=N(I)-N(u)$, or the union of the following sets for $t\in I$:
$$
 D_t=\begin{cases}
 N(t)\cap((W_0-N(u))\cup H_0),&t\in Q,\\
 N(t)-N(u),&t\notin Q .
 \end{cases}
$$
Deleting $D'$ from the tops suffices by Tight §3. For the first choice all surviving contacts are in $N(u)$. For the second, an inserted old contact has this same property, while the other possible contacts of an inserted $Q$ point are in $B$, independent and anticomplete to $W_0$. A triangle involving an inserted old contact is already excluded at that contact. Thus
$$
 \lambda_{W_0}(D')+\lambda_U(D')\le |I|-2
 \quad\Longrightarrow\quad r+g\le q-1.
 \tag{2}
$$
In particular for the full arm the threshold is at least $k_u-1+|X_u|$ where $k_u$ counts its path tips in $T$. For any $Q'\subseteq Q$, one can use the second rule and the minimum-$H'$ top on $U$ (constructed below), counting just its $H_0$ neighbours of $Q'$. This gives a single optimizer for all $Q'$, including the two path ends with duplicates removed.

There is a one-unit improvement with $p$. Restrict both minima to ambient tops accepting $p$, calling them $\lambda^p$. If either family is empty, a full guard already repairs because its violation would give $q$ points on the two domains, so both tops accepting $p$ would exist. Otherwise the threshold in (2) is **$|I|-1$** with $\lambda^p$. This follows by retaining $p$, which misses $I$. The same implication holds using exact costs in (1) instead of neighbour counts.

### An asymmetric test from the other arm

Take $I_x=B\cup Q\cup X_x$ and $E=I_x\cup\{y,v,w,l\}$, now allowing overlap with $U$. Discard the entire top of $U$ and use **all** of $B$ in $E$. On $W_0$ use a top minimizing deletions to accept $Q\cup X_x$, of cost $c_{W_0}(Q\cup X_x)$. No $B$ point sees $W_0$. The inserted $x$ contacts lie in one link, and the four roots return because $H$ is missed. Alternatively include $J$ and only $Y$ as in Tight. Consequently
$$
 |I_x|+\max(0,|J|-1)>g+c_{W_0}(Q\cup X_x)
 \quad\Longrightarrow\quad r+g\le q-1 .
$$
This calculation uses $r$ via a top of $W_0$, and $g$ via the actual price of replacing the entire $U$ selection. The two arm tests do not add their savings.

## 2. A simultaneous edit and exact elimination of the U selection

The rest concerns the case $r+g=q$. Choose any full guard with extension $I_0$ on $W_0$, and any one permitted thinning and completion from 119 §1. Write $F^+$ for that exterior. If there is no violating selection, the construction repairs. Otherwise Tight §1 gives $g>|B|,|H'|$ (these size inequalities use the unedited ambient host, and only require one full-guard trace). Put $V=W_0-I_0$.

For each $s\in V$ choose $D_s\subseteq U$ under these rules:

* $D_s$ is independent in $F^+$ and each of its points has no common neighbour with $s$ in $F^+$.
* For each $z\in U$, the set of points $s$ with $z\in D_s$ is independent in $F^+$.

Add all $sz$ for $z\in D_s$. The two domains were anticomplete. The rules exclude triangles with one or two additions, and bipartiteness excludes three. No site row contains $s$, so the additions are bare even after installation. No old mark changes in this step. Thus every violation projects back, and the strict mark decrease still holds. These are the incidence rules of Tight §2 with the centres now allowed to be **arbitrary points of $U$**.

Delete from $U$ the points joined to $p$ by a bare edge in $F^+$. On the rest form the bipartite graph $L$ of intrinsically bare pairs in $F^+$. Independent sets of $L$ are exactly the intrinsic $U$ selections compatible with $p$: the two shores are independent in $F^+$ and $p$ misses $H'$. Its independence number is at most $g$ by projection. A strict inequality immediately repairs. Suppose it equals $g$ and call the family of maximum independent sets $\mathcal K$.

**Binary reduction.** On $V$ forbid a singleton or pair $Z$ precisely when
$$
 \alpha\left(L-\bigcup_{s\in Z}D_s\right)<g.
 \tag{3}
$$
Let $\sigma$ be the largest size of a subset of $V$ intrinsically safe together with $p$ in $F^+$ and containing no forbidden singleton or pair. Then the simultaneous edit repairs **if and only if $\sigma<r$**.

To prove the reduction, order maxima of $L$ by inclusion on the $B$ shore. Intersecting the $B$ parts and uniting the other parts of two maxima gives a maximum, and so does the opposite operation: the two independent sizes sum to $2g$. Equivalently the coordinatewise majority of three maxima is a maximum (use the union of their three pairwise intersections in this lattice, with the opposite operations on the other shore). For any list of conditions “avoid $D_s$”, pairwise feasibility therefore implies joint feasibility. Otherwise take a shortest impossible list. It has length at least three. Take three maxima each meeting all conditions except possibly a different one of the first three. Their majority avoids every requested point, a contradiction.

A violation needs an $r$-set on $V$ and a member of $\mathcal K$ avoiding every assigned $D_s$ there. Thus it gives $\sigma=r$. Conversely such an $r$-set has one simultaneous partner by the majority argument. No added edge is selected. The union with $p$ accepts sites $0,3,6,12$ and has total size $q+5=C+1$. This proves exactness. All intrinsic tests use the same $F^+$, and all existence statements here are local to the assignment.

In particular even two separately avoidable centres can forbid a pair of $W_0$ points. For example, if two opposite points of $L$ are the endpoints of an isolated edge component, every maximum takes exactly one. Assign one endpoint each to two different points when legal. Neither assignment alone costs rank on $U$, but the two points cannot survive together. This is a conditional rule about a component, not an assertion that the component occurs in a first failure.

## 3. Using the restricted losses to certify a repair

There is no need to evaluate $\sigma$ in many cases. Fix **one** assignment from §2. Form a graph $J_0$ on $V$ after dropping the forbidden singletons. Use the forbidden pairs as edges, and optionally also drop points making a bare edge with $p$ in $F^+$ and add edges for intrinsically bare pairs and triangles through $p$ in $F^+$. Every potential surviving $W_0$ part is independent in $J_0$.

For $I\subseteq I_u$ choose any $D'$ from §1 and put $m=\lambda_U^p(D')$. Then
$$
 \alpha(J_0[D'\cap V(J_0)])+m<|I|
 \quad\Longrightarrow\quad\text{same-order repair}.
 \tag{4}
$$
Indeed if a violating trace has $W_0$ part $L_0$, forget its $U$ part. In the **ambient host** take any $p$-compatible top $P$ of $U$ realizing $m$. It combines with $L_0,p$ by anticompleteness, regardless of the new bare edges. Delete $D'$ from both selections and insert $I$ and $Y$. This gives at least
$$
 r+g+4+|I|-\alpha(J_0[D'\cap V(J_0)])-m>C .
$$
Thus the edited graph cannot violate. The ambient replacement $P$ need not be available in the edit. Using only the selected edited partner can overcharge $U$.

One may use an upper bound on the independence number, e.g. the number of cliques in any partition of the indicated subgraph. One may also replace $D'\cap W_0$ by **any** deletion set that makes the surviving $W_0$ selection compatible with $I$ in the host. In particular discard all possible singleton conflicts with $I$ and cover all remaining ambient triangles through $I$ on $V(J_0)$, ignoring pairs already forbidden by $J_0$. A conflict here means a forbidden set after insertion with $p$ retained. Count just the independence number on the discarded points. The same proof works. On $U$ one may use the exact cost of inserting $I$ from a $p$-compatible top.

### A local version using the path ends

Among the ambient tops of $U$ accepting $p$, take $P_-$ with smallest $H'$ part **by inclusion**. It exists by the two lattice operations in §2 applied to the ambient bare graph after discarding bare neighbours of $p$. The same proof with no $p$ gives the optimizer in §1. For any $Q'\subseteq Q$ put
$$
 T_0=(N(Q')\cap W_0)-N(u),\qquad t=|P_-\cap H_0\cap N(Q')|.
$$
Then $t$ is the simultaneous minimum for the second rule on every $Q'$. If $T_0\cap V(J_0)$ can be partitioned into fewer than $|Q'|-t$ cliques of $J_0$, (4) repairs. For two distinct path ends with $t=0$ it suffices that the remaining suppliers form one clique, even if none is individually excluded. For a single shared end with $t=0$ all its suppliers must be excluded for this particular test. For the whole $u$ arm the corresponding threshold in (4) is at least $1+k_u+|X_u|$ before subtracting $m$.

There is a variant with no $p$ dependence on the $U$ side for $I_x$. Use $T_x=N(Q\cup X_x)\cap W_0$ and $a_x=\alpha(J_0[T_x\cap V(J_0)])$. If
$$
 |I_x|+\max(0,|J|-1)>g+a_x ,
$$
the edit repairs. Drop $p$ and the whole $U$ part of a hypothetical violation, keep at least $r-a_x$ points of $W_0$, and insert the $x$-arm set with the better of the two root payments in §1.

### Exact test for a single new point

For a single $t\in I_u$, suppose one ambient top of $U$ takes $p,t$. If no such top exists the following test makes no assertion. In $V(J_0)$ consider the points forming a bare edge with $t$ in the host, and the pairs forming an ambient triangle with $t$. If the first list is empty and the second consists only of edges of $J_0$, the edit repairs. Indeed every surviving $W_0$ set takes $t$ with $p$ since $pt$ is absent. Combining with the chosen ambient top gives $r+g+5$ after the three returns. This detects all failures of compatibility with $t$ on the level of singletons and pairs allowed by $J_0$. A nonempty list of potential conflicts need not extend to an actual $r$-set.

## 4. What is still needed

For a surviving tight case every $p$-compatible pair of ambient tops must pay the full insertion cost in (1). For **each** legal simultaneous assignment the binary reduction must also leave an intrinsic $r$-set, and the supplier bounds in (4) must hold in the reverse direction for every request set. This is stronger than merely having enough neighbours on the two shores before editing. It does not prove that there is always a cheap pair of ambient tops or a legal assignment that kills the remaining suppliers. For example, common neighbours in the exterior can bar many of the desired cross additions. Neither path hypothesis alone gives the missing feasibility implication here. No common trace across assignments, exhaustive search result, or Lean formalization is used.
