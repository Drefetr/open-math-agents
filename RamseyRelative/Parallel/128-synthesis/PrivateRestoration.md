# Adversarial compression and restoration on a top

**Correction to the previous direction.** For a maximum safe selection the cheap common-neighbour cut is already impossible by the two private ranks. Thus the conditional private matching bound in [Crossing separators](CrossingSeparators.md) has an empty low-cost hypothesis for tops in a first failure. The compression problem still has an exact transversal formulation. To get a mark reduction one must also account for crossing triangles whose third point was available as a deleted tree centre.

## 1. The crossing graph itself pays

Fix a top $T=A\sqcup B$ with nonempty sides of sizes $a,b$, $a+b=C$, in a minimum-marked first failure of order $M(C)+1$. Use the [same frozen witnesses and order inputs](CrossingErasures.md#6-rigidity-at-partition-gap-one). In $O=V-T$ let $Q$ see both sides and let $L,R$ see only $A,B$ respectively. These exhaust $O$ by maximality. Put $p=\min(a,b)$.

Every safe subset of $A\cup L$ combines with all of $B$. An edge inside $T$ cannot be bare, a triangle inside $T$ is impossible, and no point of $L$ sees $B$. Thus
$$
 s(A\cup L)=a,\qquad s(B\cup R)=b.
$$
Writing $\sigma_A=M(a)-a-|L|$ and $\sigma_B=M(b)-b-|R|$, both nonnegative by smaller-cap comparison, gives
$$
 |Q|=M(C)+1-M(a)-M(b)+\sigma_A+\sigma_B\ge p+2+\sigma_A+\sigma_B.
$$
In particular no $Y$ meets the proposed price $|Q|+|Y|\le p+1$. More generally, for a partition of a top, the points seeing at least two parts number at least $M(C)+1-\sum_i M(|A_i|)$, by applying the same private-rank proof to each part. Neither statement needs minimum markedness. With fewer than $C$ selected points the opposite-side return leaves slack and this argument no longer gives the same bound.

## 2. Exact optimization over every tree compression

Use $m$ from [the universal construction](CrossingSeparators.md#2-choose-the-interference-graph-before-the-separator), ignoring forbidden sets wholly in $O$. Take all inclusion-minimal $P\subseteq O$ with $m(T\cup P)>C$. Write $\mathcal F(P)$ for the original forbidden sets contained in $P$, a nonempty family. Call $P$ forced for the split if **every** member meets both $L,R$ and avoids $Q$. Put
$$
                 D_P=\bigcup_{f\in\mathcal F(P)} f.
$$
For $Y\subseteq L\cup R$ the following are equivalent.

1. Some permissible tree compression has no crossing edge between $L-Y$ and $R-Y$.
2. $Y$ hits $D_P$ for every forced $P$.
3. The rank is at most $C$ after relaxing exactly the forbidden sets meeting both $L,R$ and avoiding $Q\cup Y$. This is a constraint relaxation. All vertices, including $Q\cup Y$, remain selectable.

For the first equivalence, choose a conflict separately for each minimal set. A conflict meeting the deletion can centre its tree at a deleted point. A surviving straddling conflict forces a crossing edge in every tree. For the second equivalence, any relaxed excess trims to a minimal $P$ inside its outside points, so all conflicts in $P$ are relaxed. Conversely a maximizing selection for $m(T\cup P)$ contains all of $P$ by minimality and has no other conflicts. This proves the equivalence.

Consequently $\min_H\nu(H[L,R])=\tau(\{D_P:P\text{ forced}\})$ by bipartite matching and cover duality, with zero for the empty family. This optimizes the compression for one split. Different splits may have different optimizers. Hitting $P$ itself would give the wrong test. In fact every forced $P$ **contains** a point of $Q$ although none of its conflicts uses one, by the restoration argument below.

## 3. A simultaneous repair test on the common neighbours

Erase any nonempty set $E$ of marks between $L,R$, keeping all vertices. No new triangle is created. Every safe $(C+1)$-set $S$ after this change has only original conflicts meeting both $L,R$, because original bare edges remain and every lost triangle used an erased edge. This time a triangle can have its third point in $Q$. The following argument applies to **any** $(C+1)$-set with only such crossing conflicts, including relaxed excesses from section 2.

Write $A_0=S\cap A$, $B_0=S\cap B$, $D=S\cap Q$, $L_0=S\cap L$, $R_0=S\cap R$. Put
$$
 c_A=a-|A_0|-|L_0|,\qquad c_B=b-|B_0|-|R_0|.
$$
Both are nonnegative by section 1 and $c_A+c_B=|D|-1$, so $D$ is nonempty. For any safe base $U$ disjoint from $D$ let
$$
 r(U,D)=\max\{|J|:J\subseteq D,\ U\cup J\text{ safe in }G\}.
$$
The two restorations force
$$
 r(A\cup B_0,D)\le c_B,\qquad r(B\cup A_0,D)\le c_A.                  \tag{1}
$$
Indeed a choice for the first base can take all of $R_0$. Any newly introduced conflict must meet $A$ and $R_0$, which have no edge between them, since $B_0\cup D\cup R_0$ was safe. The resulting selection has size at most $C$. The other side is symmetric.

**Repair criterion.** For each nonempty $D\subseteq Q$ and $A_0\subseteq A,B_0\subseteq B$ with $A_0\cup B_0\cup D$ safe, test
$$
              r(A\cup B_0,D)+r(B\cup A_0,D)\ge |D|.                 \tag{2}
$$
If it always holds, all private crossing marks can be erased together, giving strict descent when any exist. Thus in a first failure each split with such a mark has a failing trace. One may restrict the test for a specified $E$ to traces that can be extended to contain the endpoints and tip of some destroyed triangle, are internally safe after erasure, and have two private sides large enough for (1). Any actual escape must pass these filters. The test uses one common trace, but the two restored selections are compared separately. They may reuse the same point of $D$.

A simpler sufficient test assigns each point of $D$ to one of the two bases so that both assigned sets are safe there. This is 2-SAT. A bare edge or triangle with one assigned point forbids a colour, and a triangle with two assigned points and one base point forbids their joint assignment to that base. No conflict lies entirely in $D$. A partition proves (2), but failure of the partition alone does not imply failure of (2).

Equivalently let $k_A,k_B$ be the minimum numbers to discard from $D$ to fit the respective bases. An escape requires $k_A+k_B\ge |D|+1$. For each base form the list of singleton and pair constraints on $D$ above. Some point of $D$ must occur in both lists, since deleting all listed points on each side would otherwise cost at most $|D|$ in total. Thus a common neighbour must actually participate in conflicts on both restorations. When $|D|=1$ it must be individually blocked on both sides.

## 4. Which marks are protected by the omitted tips?

For a fixed $Y$ satisfying section 2, erase all private crossing marks whose **every** incident triangle avoids $Q\cup Y$. Every lost triangle belongs to the relaxed family, so the resulting cap is at most $C$. Hence in a minimum-marked first failure every private crossing mark has a tip in $Q\cup Y$. More precisely every actual erasure witness $S_e$ for such a crossing mark must contain a tip in $Q\cup Y$, since otherwise it survives the relaxation. This holds for all witnesses, including multiple-tip witnesses. For $Y=\varnothing$, a sharp triangle wholly on the private sides therefore rules out an avoidable compression.

The converse obstruction is real. On the icosahedral module every split with a private crossing mark admits a zero-cost private compression, yet simultaneous erasure fails on all 120 such splits. All 1,680 escaping selections counted with their splits have only crossing triangles with common-neighbour tips. Thus a tree centre discarded in the compression can be exactly the point needed for an actual mark. The module is a local regression, not a first failure.

## 5. Every mark gives a family of tests at zero labels

At the [global zero-label endpoint](DepthRefinement.md#5-what-a-zero-label-maximum-would-force), fix any mark $e=xy$. Open $x,y$ with the row of all their common neighbours, independent by $K_4$ exclusion. Pair resistance supplies a top $T$ outside the endpoints and all tips. Thus $X=N_G(x)\cap T$ and $Z=N_G(y)\cap T$ are disjoint and nonempty. For **every** split with $X\subseteq A$ and $Z\subseteq B$, the edge $xy$ runs between the private sides. The same fixed $S_e$ passes (1) for every such split. In particular the absence of private marked splits cannot explain resistance at zero labels.

There is a simultaneous test using just the tips of $e$ in this witness. On $T$ join two points whenever both see some one tip in $S_e$. If $X$ and $Z$ are disconnected from one another in this graph, take $A$ to be the union of the components meeting $X$. No witness tip then belongs to $Q$. Every original conflict of $S_e$ is a triangle on $xy$ with a private tip, so it survives as an excess after the relaxation of section 2 with $Y=\varnothing$. Trimming gives a forced $P$ inside $S_e-T$. Its required common point is **not** a tip of $e$.

Thus if every such split admits a compression with zero private matching, the witness tips alone must link $X$ to $Z$ in this graph. For a single witness tip it must see a point of each. This is conditional on avoidability for those splits. Different edges may use different tops.

**Reverse separation.** Take a triangle on three leaves, each joined to its own selected point, and a seventh point joined just to all three selected points. The three selected points form a top. Without the seventh point take at most one per matched pair, and with it take at most two leaves. For each split of this top the seventh point plus all three leaves is a relaxed excess with a forced triangle. Yet erasing both private crossing marks leaves the remaining triangle edge bare, so that excess fails. In fact any new excess must contain all three leaves and is blocked. Thus a forced compression conflict does not itself certify failure of actual erasure either.

**Remaining barrier.** At every private marked split there must be a deficient common trace as in (1), with actual surviving supports after the proposed erasure. If the compression is avoidable, single-edge escapes must additionally use the specified guarding tips. If there are no private crossing marks the erasure gives no descent. The simultaneous deficiencies have not been excluded.

Run [private_restoration.py](private_restoration.py) with assertions enabled. On all labelled five-vertex $K_4$-free graphs it checks 7,760 top splits, 2,160 cover tests and 60 forced cases. On the icosahedral module it checks 3,472 top splits and 1,200 cover tests. It recomputes forbidden sets after erasure and checks (1) on every qualifying excess. Order and general repair proofs remain on paper.
