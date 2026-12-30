# Crossing separators and expansion through outside conflicts

Fix one minimum-marked first failure $G$ of order $M(C)+1$, a safe set $T$ of size $C-d$, and the spanning graph $K_T$ of all edges between $T$ and its complement $O$. We use [the same order inputs](CrossingErasures.md#6-rigidity-at-partition-gap-one), including $C\ge13$. Throughout, ranks $s$ use the original forbidden sets (bare edges and triangles), even when a selected edge loses its last supporting tip to a deletion.

**Follow-up correction.** For a top with no selected deletion the private ranks already give $|Q|\ge p+2$. The low-common-neighbour alternative below is vacuous in that case. See [private restoration](PrivateRestoration.md) for the direct proof and the adversarial compression test.

**Result.** One outside graph chosen before *any* separator gives the joint price and a path packing for every split of the surviving selected vertices. With all three edges of each chosen outside triangle retained, either the crossing graph already supplies the basic price in direct paths or the combined price rises by at least one. At a maximum the extra paths reduce to a matching between private neighbourhoods.

## 1. The separator price

Delete arbitrary $Z$ and group the components of $K_T-Z$ into $W,R$. Put $t=|W\cap T|$, $u=|R\cap T|$, $p=\min(t,u)>0$ and $d'=C-t-u=d+|Z\cap T|$.

The [component compression](ComponentInterference.md#2-compress-the-replacement-choices-once) on these residual components with threshold $d'$ gives a graph $H_Z$ on $O-Z$. Indeed any surviving forbidden set meeting $T$ is connected by its own crossing edges, even if some other edge of $T$ lost an outside witness. A minimal excess again gives $C+1$ locally selected points and a forbidden set wholly among the additions. A cover $Y$ of the crossing edges of $H_Z$ forces
$$
                 s(W-Y)+s(R-Y)\le C.                              \tag{1}
$$
The same trimming proof applies. The original $S_e$ need not survive $Z$, and we do not require that it does.

Allocate unused cap to reach $a=t+r$, $b=u+d'-r$ with $0\le r\le d'$. Both are below $C$. By smaller-cap comparison and bipartite matching and cover duality,
$$
 |Z|+\nu(H_Z[W,R])\ge |Z|+\min_r\{[|W|-M(a)]_+ +[|R|-M(b)]_+\}
 \ge p+2.                                                        \tag{2}
$$
Indeed $|W|+|R|=M(C)+1-|Z|$ and the ordinary merge gives $M(C)+1-M(a)-M(b)\ge\min(a,b)+2$. This calculation does not require preservation of the full cap in the residual graph.

## 2. Choose the interference graph before the separator

Ignore just the forbidden sets wholly in $O$ and denote the resulting rank by $m$. Keep inclusion-minimal $P\subseteq O$ with $m(T\cup P)>C$. Each has score $C+1$, and every maximizing selection contains all of $P$ since removing a point costs at most one. Consequently $P$ contains an original forbidden set. Choose any one such set for each $P$, once.

* In $H$ keep a bare edge or any two edges spanning a chosen triangle.
* In $H^+$ keep the whole chosen edge or triangle.

Both graphs live on $O$ and use only edges of $G$. Neither is required to coincide with a particular $H_Z$. In particular an outside triangle needs a spanning tree here even when only two components of a later cut meet it.

**Universal cover lemma.** For either graph $J$, delete any $D$ and group components of $(K_T\cup J)-D$ arbitrarily. The sum of frozen block ranks is at most $C$.

Indeed, the union of local maxima avoids every forbidden set meeting $T$, since each surviving such set lies within one block. If the sum exceeds $C$, the outside points of this union contain a retained $P$, even if some selected vertices were deleted. The definition of $m$ allows all of $T$ back during trimming, but the chosen forbidden set lies wholly in $P$ and hence in the original union. Its tree avoids $D$ and connects it inside a single block, impossible.

Taking $D=Z\cup Y$ proves (1) and (2) with the **same** $J$ for every $Z,W,R$. This construction can also be constrained by fixed erasures. If $S_e$ contains no original triangle meeting $T$, then $m(T\cup(S_e-T))>C$, and every trimming inside $S_e-T$ chooses a triangle on $e$. If it does contain such a triangle, its crossing edges already connect that triangle in $K_T$ prior to deletions.

## 3. Equality requires a triangle through each separator point

Suppose $D$ separates sides $L,B$ in $K_T\cup J$ with surviving selected counts $t,u>0$ and $|D|=p+2$. The order inequalities force both sides to have full orders $M(a),M(b)$ at the allocated ranks and $\min(a,b)=p$. Their actual ranks equal the allocations by strict increase of $M$. For **each** $x\in D$ we have
$$
                    s(L+x)=a+1,\qquad s(B+x)=b+1.
$$
Otherwise the enlarged piece violates smaller-cap comparison. Take these two local selections together, sharing $x$. They have union of size $C+1$ and are safe on each side with $x$.

Any forbidden set meeting $T$ in this union must be a triangle through $x$ with one point on each side. If $x\in O$ both other points must belong to $T$, since an opposite-side selected and outside pair would be a crossing edge of $K_T-D$. If $x\in T$ both other points must lie outside $T$ by the same reasoning and safety of $T$.

If there is no such mixed triangle, the union exceeds the threshold for $m$. Trimming forces a chosen outside triangle through $x$ with one point on each side. Indeed the chosen conflict must cross and its tree cannot cross after deleting $x$. Thus $x$ is the centre of its chosen two-edge tree. This alternative is impossible for $H^+$, whose third edge would still cross. These are necessary alternatives for each individual restoration, without assuming the restoring selections coincide.

**Strict price.** In (2) with $H^+$, if $\nu(H^+[W,R])>0$ the joint cost is at least $p+3$. Otherwise at equality every point of a nonempty minimum cover $Y$ would have to be a common neighbour of two surviving selected points on opposite sides. Such a point already connects them in $K_T-Z$, impossible. The same argument applies to a separator-specific compression retaining the entire chosen forbidden set, by trimming the restored union on the components of $K_T-Z$ for $x\in Y$. It need not apply to $H$ with an arbitrary tree centre.

## 4. Optimize over all separators by one path problem

Fix $X\subseteq T$, split $T-X=A\sqcup B$ into nonempty sides, and now put $p=\min(|A|,|B|)$. For $J=H$ or $H^+$, minimize $|Z|+\nu(J[W,R])$ over all $Z$ with $Z\cap T=X$ and all groupings separating $A$ from $B$ in $K_T-Z$. This is exactly
$$
 |X|+\kappa_O(A,B;(K_T\cup J)-X),                                \tag{3}
$$
where only outside vertices may be cut. A cover completes a crossing separator to a separator of the union. Conversely a separator of the union leaves a grouping with zero interference across it.

There is a canonical way to evaluate (3). Partition $O$ according to neighbourhoods in $A,B$ into common neighbours $Q$, private neighbours $L_A,L_B$, and points $F$ seeing neither. All of $Q$ must be removed. After that, paths between the terminals reduce exactly to paths in $J-Q$ from $L_A$ to $L_B$, including their endpoints in the unit capacities. Trim each path to have internal vertices only in $F$. Conversely attach selected neighbours at either end. Thus for the maximum number $\lambda_J$ of these vertex-disjoint outside paths, integral vertex flow gives
$$
 \boxed{\min_{Z,W,R} (|Z|+\nu(J[W,R]))=|X|+|Q|+\lambda_J\ge p+2.}    \tag{4}
$$
The paths through $Q$ use just two crossing edges each. Selected endpoints may repeat. If $|X|+|Q|<p+2$, then
$$
                  \lambda_{H^+}\ge p+3-|X|-|Q|.                   \tag{5}
$$
Indeed equality at $p+2$ would require every outside separator point to be in $Q$ by section 3. Even when $|X|+|Q|=p+2$, equality requires **every** common neighbour to support an edge of $G$ between $A$ and $B$ in a restoring triangle. A common neighbour with no such edge rules equality out. In the tree version, every extra point of a tight outside separator beyond $Q$ must be a chosen tree centre.

More generally any two disjoint nonempty subsets of $T$, with the other selected points allowed internally, admit at least the smaller subset size plus two paths in $K_T\cup H$ disjoint on all nonterminal vertices. Every separator avoiding the terminals has at least that cost by grouping the residual components and applying the universal lemma and the merge. Use unit capacities on nonterminals and unbounded terminal capacities. This is a set-to-set packing, with no prescribed pairing.

### A matching even before routing through neutral points

The neutral vertices satisfy $s(F)\le d+|X|$ because any safe subset combines with $T-X$. Thus $|F|\le M(d+|X|)$. At most $|F|$ disjoint paths use an internal point, giving
$$
 \nu(J[L_A,L_B])\ge \lambda_J-|F|.
$$
If $T-X$ is inclusion-maximal in $G-X$ **with frozen witnesses**, then $F$ is empty. In particular for a top and $X=\varnothing$, (4) is exactly the common-neighbour count plus a matching between private neighbourhoods. Whenever $|Q|<p+2$, the whole-conflict graph requires at least $p+3-|Q|$ disjoint private pairs. This applies even when $K_T$ is connected. These pairs are disjoint on their displayed endpoints, not necessarily on third tips.

A separate one-sided expansion bound holds already in $K_T$. For nonempty $A\subseteq T$ remove $A$ and all its outside neighbours. Every safe remainder selection can take back $A$, since a mixed triangle would need an outside neighbour and $T$ is safe. Consequently
$$
 |N_{K_T}(A)|\ge\Delta_{|A|}(C)+1-|A|.
$$
For $|A|\le C/2$ this is at least $M(|A|)+2$. Large private neighbourhoods alone give no lower bound on their mutual matching.

## 5. Scope and checks

The argument forces expansion in the augmented graph. For positive residual deficit it leaves open whether the original crossing graph itself supplies enough common neighbours. The remaining possibility is that each thin crossing cut is compensated by the required disjoint paths through outside conflicts, for every allowed compression. The graph used for (3) is fixed during minimization. Optimizing over independently rebuilt graphs $H_Z$ is a different problem.

Run [crossing_separators.py](crossing_separators.py) with assertions enabled. On all labelled five-vertex $K_4$-free graphs it checks the universal rank inequality over all cuts and deletions with selected points on both sides, including deletions meeting $T$. It allows an adversarial choice per minimal set. A crossing triangle admits a noncrossing tree after deletion exactly when its third point is deleted. The checks also test the restoration alternatives whenever the two rank increases occur and the side ranks sum to the cap. There were 127,980 splits including 37,305 from connected crossing graphs, 44,745 with selected deletions and 4,685 restorations. In 60 restorations the tree-centre alternative was necessary. For one deterministic full-conflict projection the script independently compares direct separator-plus-matching minimization with explicit path packing on 40,540 splits and a further 56 on a seven-cycle, including 14 with paths through neutral vertices. These are local checks. The symbolic conclusions are paper proofs.
