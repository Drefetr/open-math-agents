# Round 6 · 62 · Replacing a marked component

**The unrestricted bridge remains open.** The main order result is the following exclusion. Write $M(c)=R(3,c+1)-1$, with $M(0)=0$. Assume comparison at all smaller caps, and $C\ge8$. In a finite $K_4$-free graph of safe cap at most $C$, the following test allows **one vertex deletion**.

> Delete zero or one vertex and recompute the marks. Suppose a cut exists where all crossing edges are bare, the set of their endpoints on each shore is independent, and each shore has a vertex with no crossing edge. Then the **original** order is at most $M(C)$. Without a deletion the proof gives at most $M(C)-1$.

No signing or minimum-marked assumption is needed. The cut can have arbitrarily many edges. For nested exterior neighbourhoods of a nontrivial marked component both endpoint sets are automatically independent, and only the exterior needs the noncontact test. Even if all exterior vertices have contacts, the same comparison holds when the component has rank below $C$. The proof augments a block at a smaller cap **before** using its order. It also gives a two-maximal-row test and pays larger deletions in the presence of spare rank.

There are two separate results about preserving the cut.

* [Local](Local.md) constructs actual replacements at arbitrary ranks, with a scalar test for a chain and a grouping test for two maximal neighbourhoods with any overlap and subrows. Two new contact labels can use the same vertex of an extremizer. Three labels can do so when one belongs to the opposite exclusive part.
* [Obstruction](Obstruction.md) gives an exact reduction to triangle splitting with an exterior matching. The rank inequalities alone are simultaneously feasible. A family of forced nonedges makes the full task impossible, and **any one** of them can be released by deleting a single cross edge to obtain a full comparison. This is a limitation of the prescribed cut, below the first-failure order.

All new general results here are paper proofs. The finite checks are separate in §6.

## 1. The exact fixed-cut problem

A bare edge lies in no triangle. Every other edge is marked. A safe set avoids bare edges and triangles. Write $S(H)$ for its maximum size and $\rho_H(E)$ for the maximum on labels $E$ **using the marks of $H$**. In particular $S(H[E])\le\rho_H(E)$, since a surviving edge of an intrinsically safe set still has a triangle witness in $H$. The reverse fails on a pair from a triangle.

First take a connected component $A$ containing an edge in the graph of marked edges, with triangle-free exterior $B$. All cross edges are bare, so each row $U_b=N_G(b)\cap A$ is independent and adjacent vertices of $B$ have disjoint rows. Put
$$
 X=\bigcup_{b\in B}U_b,\qquad T=A\setminus X,\qquad
 Y=\{b:U_b\ne\varnothing\},\qquad Z=B\setminus Y .
$$
Keep every pair except the pairs inside $A$, and install a triangle-free graph $J$ there. Triangles with two exterior vertices are still impossible by disjointness. Those with one exterior vertex are excluded **exactly** by independence of every $U_b$ in $J$. It suffices to test the inclusion-maximal rows. The resulting graph is triangle-free. Its cap is at most $C$ exactly when
$$
 \alpha(J[A_I])\le C-|I|,\qquad
 A_I=A\setminus\bigcup_{b\in I}U_b,\qquad I\text{ independent in }G[B].       \tag{1}
$$
Indeed for fixed $I$ every independent subset of $J[A_I]$ is available and these are all choices. Include $I=\varnothing$.

**Several components.** The argument applies verbatim to any cut with all crossing edges bare, using **safe** $I$ in $G[B]$ instead. There is no crossing triangle before or after, so marks inside $B$ agree with $G[B]$ throughout. Every edge newly present inside $A$ and every crossing edge is bare. The output is $K_4$-free, with no marked edge in $A$. In particular a successful replacement strictly reduces the marked count if $A$ contained a triangle. Recompute the tests if another component is treated later. Simultaneous independent solutions calculated against different old exteriors need not have been tested against each other.

**Compression.** Put $F=A_I\cap X$ and retain just $c_F=\min(C-|I|)$ among equal traces. Discard $(F,c_F)$ if a strictly larger $F'$ has $c_{F'}\le c_F$. The remaining demands suffice by monotonicity on the fixed graph $J$. This discarding does not remove the original boundary independence requirements. The uncompressed bounds imply $\rho_{G[A]}(T\cup F)\le c_F$ by taking unions in the original graph. The least $c_F$ is $s=C-S(G[B])$.

For nested $U_b$, writing $k_F=|F|$, [Local §1](Local.md#1-nested-neighbourhoods) proves the sufficient condition
$$
             |T|+\max_F(k_F-2(c_F-s))_+\le M(s).
$$
For two incomparable maximal rows use [Local §§2–4](Local.md#2-two-incomparable-maximal-neighbourhoods). In particular $s\le3$ always suffices there. None of these constructions requires an inductive comparison respecting even one prescribed pair. The [example](Obstruction.md) has $|A|\le 2S(G[A])$ and still no solution of the full fixed-cut problem.

## 2. An order theorem with deletions

Work under the smaller-cap hypothesis. At a first failing cap one can take $|G|=M(C)+1$ by induced restriction. Also $C\ge8$ by the predecessor-link signing proof of [39, Interface §2][39]. A signing splits every triangle, so either sign with all bare edges gives a triangle-free comparison. No such signing is assumed here.

Delete a set $D$ of $d$ labels and form $K=G-D$ with **intrinsic** marks. Let $S(K)\le c\le C$. Take any bare cut $A,B$ of $K$ and define $X,Y,T,Z$ there as in §1. Put
$$
       t=\rho_K(T),\quad u=\rho_K(Z),\quad e=c-t-u .
$$
The ranks use the same $K$ throughout. Since $T$ is anticomplete to $B$ and $Z$ to $A$,
$$
         S(K[A])\le t+e,\qquad S(K[B])\le u+e,\qquad e\ge0.      \tag{2}
$$
For $c\ge3$ write $b(c,j)$ for any proved allowance $M(c+j)-M(c)\ge b(c,j)$, using zero at $j=0$. For instance use $4j$ by [59][59], or the recursive $B(c,j)$ from [60, Bridge §1](../60-synthesis/Bridge.md). The latter includes additional paper inputs. We use no five-point one-step assumption.

### Padding one shore

Suppose $X$ is independent. Add $e$ independent new points to $K[A]$, each adjacent precisely to $X$. All new edges are bare and no old marking changes. Sets omitting the points satisfy (2). A safe set using them takes its old part from $T$, of rank at most $t$, so the augmented cap is at most $t+e=c-u$.

More generally let $g$ be the number of extra points from **any** proved augmentation of $K[A]$ at this same cap, including zero or §3 below. Suppose
$$
 1\le u<c,\qquad \max(u,c-u)\ge3,\qquad m=\min(u,c-u).
$$
Smaller-cap comparison on the augmented graph and on $K[Z]$ gives
$$
 |A|+g\le M(c-u),\qquad |Z|\le M(u).
$$
One can use any certified saving $\sigma\ge0$ in the sum of these last two upper bounds. By the [two-block merge][59],
$$
 |G|\le M(C)+d+|Y|-g-\sigma-m-1-b(c,C-c).                       \tag{3}
$$
This pays for all deleted labels and the unused contacts whenever the excess on the right is nonpositive. No old labels need survive the merge. Existence of a triangle-free graph of order $M(C)$ suffices, by restriction.

### Independent supports on both shores

Assume $X,Y$ independent and $t,u>0$. Exchange shores if necessary to have $u\le t$. Then $m=u$, $g=e$ and $|Y|\le u+e$ by (2). Thus for $c\ge5$,
$$
                    |G|\le M(C)+d-1-b(c,C-c).                  \tag{4}
$$
This proves the opening theorem at $c=C$. A useful strengthening in this orientation replaces $1$ by $1+(u+e-|Y|)+\sigma$. In particular a small exceptional set of exterior labels may be discarded if removing it leaves such a cut and its size is covered by this quantity plus the allowance. The cut and ranks are tested **after** removal. Even newly bare edges must be included.

For a chain of nonempty rows, $X$ is the largest row and $Y$ has a common neighbour in it. If the rows are all empty then both supports are empty. When $A$ contains a triangle, $T$ is nonempty. Consequently a chain with $Z\ne\varnothing$ is covered.

### The end with no exterior noncontact

Suppose $B=Y$ is independent and $X$ independent, with $B\ne\varnothing$. Now $u=0$ and $e=c-t\ge|B|$. When $c<C$, padding by $e$ proves $|K|\le M(c)$ by induction and pays $d\le b(c,C-c)$ for $c\ge3$. At $c=C$ one cannot invoke induction at this rank. If $S(K[A])\le C-1$, pad by $e-1$ instead. Then
$$
             |G|\le M(C-1)+1+d\le M(C)-3+d.
$$
This covers up to three deleted labels. With $S(K[A])=C$, the remaining case, all missing pairs of $X\times B$ can be inserted as bare edges since both supports are independent. This is an allowed change for the unrestricted problem. The exterior then consists of independent vertices having the same neighbourhood. Section 4 treats that configuration directly.

## 3. Two maximal rows and a general augmentation rule

In §2 suppose the maximal rows are $U,V$ and write $b_Q$ for the rank in $K[B]$ of labels whose rows lie in $Q$, for $Q=U,V,X$. Put
$$
      h_U=b_U-u,\qquad h_V=b_V-u,\qquad h_X=b_X-u .
$$
All are nonnegative since the rows on $Z$ are empty. One can use
$$
 g=\begin{cases}
 h_U+h_V & U\cap V=\varnothing,\\
 \min(h_X,h_U+h_V)& U\cap V\ne\varnothing .
 \end{cases}                                                    \tag{5}
$$
For each $Q$, the old rank on $A\setminus Q$ is at most $c-b_Q$, by union with a maximizing safe set of the indicated exterior labels. Add up to $h_U$ points with row $U$ and $h_V$ with row $V$. When the rows are disjoint put all edges between the two types. Otherwise leave the points independent and limit their total to $h_X$. One type of selection costs at most $h_Q$ and excludes $Q$. A mixed selection, when permitted, excludes $X$. In each case the resulting cap is at most $c-u$. Disjoint rows on adjacent points and row independence guarantee bare new edges. This proves (5), with no condition on smaller subrows, ranks or the marked components in $B$.

For example, let $u=1$, $c\ge5$, $d=0$ and suppose $Y$ splits into two independent groups of labels with rows contained respectively in $U,V$. If $U,V$ intersect, additionally suppose $Y$ is independent. Then $h_U+h_V\ge |Y|-2$ and in the intersecting case $h_X\ge |Y|-1$. Thus (3) pays. This includes the case of exactly two distinct nonempty rows without subrows, since equal nonempty rows force independence and intersecting rows cannot occur at adjacent vertices.

For many rows one can use a triangle-free graph on the extra points with independent rows in $A$ disjoint along edges. For each nonempty independent selection $J$ of points let $Q$ be its union of rows. Require $|J|\le b_Q-u$, using the same definition of $b_Q$ for this $Q$. The identical union proof gives the augmentation. These are sufficient conditions for (3), not a claim that an optimal input to the merge must be obtained this way.

## 4. Reducing the marked count at the remaining end

At the first failing cap minimize the number of marked edges among **all** $K_4$-free graphs of order $M(C)+1$ and cap at most $C$. When explicitly using completion, maximize the bare count subject to that minimum, as in [37][37]. This second optimization gives diameter at most two by adding any pair at distance greater than two as a bare edge.

In a completed host at least one of $T,Z$ is empty on every bare cut. A point in each would have no common neighbour. If $A$ contains a triangle and there are at most two maximal rows, $X$ is a union of two independent sets and cannot contain that triangle. Thus $Z$ is empty. For nested rows, completion also gives $X\times B$ in full. These conclusions concern this optimized host only. For example (4) still matters on a cut obtained by deleting a label, where completion need not hold.

Here is a separate test using just minimum marked count. It works at any set $B$ of $y\ge1$ independent vertices with common full neighbourhood $X$ independent, even if the rest of the graph has several marked components. Write $T=V(G)\setminus(B\cup X)$ and $p=C-y$. For a nonempty set $D$ of $k$ marked vertices outside $B$ put
$$
 H=G-(B\cup D),\qquad X'=X\setminus D,\qquad T'=T\setminus D .
$$
Use the marks of $H$, including when testing sets entirely in $T'$. Here $\rho_H(T')\le p$ since those sets lift to $G$ and can take all of $B$.

**Test.** Take $y+k$ independent subsets $R_i$ of $H[T']$, allowing empty rows. Put $E_i=N_H(R_i)\cap X'$. The following two conditions together contradict minimality.

1. For $0\le r<k$, every $H$-safe set of size $p-r$ in $T'$ meets at least $k-r$ of the rows, counted by index.
2. For every nonempty index set $J$ with $\bigcap_{i\in J}E_i\ne\varnothing$,
   $$
                  |J|+\left|\bigcap_{i\in J}E_i\right|\le y.       \tag{6}
   $$

Keep $H$ and install $y+k$ independent sites with rows $R_i\cup(X'\setminus E_i)$. All new edges are bare. In a safe selection taking sites $J\ne\varnothing$, the old part in $T'$ has size $p-r$ for some $r\ge0$. If an $X'$ label is taken, it lies in the intersection in (6), so the sites and $X'$ labels together contribute at most $y$. Without $X'$ at most $y+r$ sites can be taken by condition 1, trivially so for $r\ge k$. Both totals are at most $C$. With no sites use restriction. At least one marked edge was removed and none was introduced. This proves the test.

**Consequences and ways to check it.**

* With all $R_i$ empty, minimality forces $\rho_H(T')\ge p-k+1$. For every single marked deletion a full $p$-set must survive with the indicated intrinsic witnesses. When $k=1$, condition 1 asks only to hit those sets jointly.
* With $k=1$, for **each** family of $y+1$ rows satisfying (6), **some** $H$-safe $p$-set in $T'$ misses their entire union. To certify (6), sort the nonzero omission sizes in decreasing order $d_1,\ldots,d_l$. It suffices that $d_i\le y-i$ for all $i$, since a nonempty intersection of $i$ omissions has size at most $d_i$. In particular one can try partitioning $N_{H[T']}[v]$ into independent rows for any $v\in T'$. It hits every $p$-set, since otherwise $v$ could be added. The omitted contacts still need checking.
* A source of rows specific to the original host is any $W\subseteq X$ of size $y+k$, if available. Each of the sets in condition 1 is individually blocked in $G$ at **at least $k-r$** points of $W$. Otherwise more than $y+r$ points could be added together since $X$ is independent. For $k=1$ take all old bare contacts of $W$ on $T'$ and a vertex cover of the edges on $T'$ with a common neighbour in $W$ that remain marked in $H$. Every blocked trace meets this set. It suffices to partition it among at most $y+1$ independent rows passing (6). For larger $k$ a cover without distinct row hits need not give condition 1.

For another necessary bound delete $B\cup X$ in the original host. The remaining rank is at most $C-y$, so
$$
            |X|+y\ge 1+M(C)-M(C-y) .
$$
For $C-y\ge3$ this requires at least $1+b(C-y,y)$ in total. Thus, for instance, the residual one-vertex exterior with rank $C$ on the marked side has at least four contacts. None of the tests supposes a short signing deletion.

## 5. Scope and hand-off

* For one marked component with triangle-free exterior, (1) and the boundary condition produce a full comparison directly. With several components at a minimum-marked failure, a solution for even one component is impossible. In an arbitrary host the order tests §2–3 already apply to any bare cut, including unions of components.
* **First unresolved implication for a chain.** After the order exclusions it remains possible in this argument that $B$ consists of independent twins, $S(G[A])=C$, and every choice in §4 fails. Even one exterior vertex is included in this gap. A useful next claim would be that for some marked deletion the surviving $p$-sets admit the joint hit of §4 subject to (6), or that failure of every such hit forces a further rank drop on a smaller restriction. For two maximal rows, (2) of [Local](Local.md) and (5) above are sufficient tests only.
* **Spanning component.** A connected spanning marked graph has no nontrivial bare cut. One concrete sufficient additional claim is a vertex whose deletion and intrinsic remarking expose a bare cut with independent supports and a noncontact on each side. Equation (4) pays for that vertex. More generally it suffices to expose the cut after $d$ deletions at cap $c\ge5$ with $d\le 1+b(c,C-c)$, or to prove the more precise inequality (3). A separator in the underlying marked graph alone need not certify these conditions. No such structural claim is assumed.
* For synthesis, test all post-deletion cuts with their actual intrinsic ranks before seeking a boundary-preserving comparison. On a fixed cut retain the maximal original rows and the undominated rank demands as separate lists. The [guard example](Obstruction.md) explains why merging those lists into a scalar smaller-cap assertion loses information. It also shows a case where one should change the cut first.

## 6. Verification and provenance

**Paper and Lean.** The comparison uses the existing [59 merge and four-point iteration][59]. The optional recursive allowance from [60](../60-synthesis/Bridge.md) includes paper results. The predecessor-link input is from [39][39]. Related methods are [Gluing](../../Gluing.md), [37, Obstruction][37o], [38, intrinsic replacements][38] and [38, Rigidity][38r]. No new Lean proof or replay is claimed. No certificate, import or endpoint is changed.

**Finite controls.** Run from the repository root with standard Node.js, without packages.

~~~sh
node RamseyRelative/Parallel/62-component/check.js
~~~

The same JavaScript source was executed in V8 with the output sink supplied by the runner. It returned

~~~json
{"prefix":1625687,"packing":11916,"masks":762624,"matching":441,"guards":64,"descent":35,"descentSets":6095}
~~~

The inputs are generated in the script. It checks individual prefix inequalities for $s\le25,c_F\le40$, builds two three-label groups on every labelled triangle-free graph of orders two through five with every eligible ordered pair and reserve, and computes independent ranks for all 64 new-label masks. It checks the group matching formula by exhaustive recursion for lists of length at most five on each side. On four labels it tests every internal graph against the actual three guard edges, retaining precisely the six nonmonochromatic triangle patterns with the fourth label isolated. It also enumerates the contact and site masks in (6) for three sites, three remaining contacts, $y=1,2$ and $0\le r\le6$. Counts refer to the loops in the script, including repeated graphs under different choices. These small controls are independent of the general proofs. In particular the impossibility claim is proved over all candidates in [Obstruction §3](Obstruction.md#3-exact-solution-criterion-and-independent-check), with a separate direct independent-set argument.

**Source.** Repository `Drefetr/open-math-agents`, source `research/rr-60-synthesis` refreshed at `ec36dac83749dea747cebcba658966d24645b8a3`, identical to the requested reference. The assigned branch `research/rr-62-component` was absent and was created at that exact commit. The execution environment failed during startup. I used the GitHub connector for the isolated branch, source reads, publication and verification. The earlier work was read at the pinned commits below, separately from the synthesis. Only `RamseyRelative/Parallel/62-component/` is in scope.

[37]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/README.md
[37o]: https://github.com/Drefetr/open-math-agents/blob/79be93ee8aaaa694c942c6a3cce9547424869259/RamseyRelative/Parallel/37-descent/Obstruction.md
[38]: https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/README.md
[38r]: https://github.com/Drefetr/open-math-agents/blob/0d417841f98731f6e04e6562298afb6010e1f94a/RamseyRelative/Parallel/38-exchange/Rigidity.md
[39]: https://github.com/Drefetr/open-math-agents/blob/3fe814e16894b2e9281cd7eca29f9af336de1719/RamseyRelative/Parallel/39-separator/Interface.md
[59]: https://github.com/Drefetr/open-math-agents/blob/1ad943d7bbf570823dad75738c089bb58ca2e0e5/RamseyRelative/Parallel/59-gap/Merge.md
