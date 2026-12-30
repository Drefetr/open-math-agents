# Adaptive returns on arbitrary matched regions

**Result.** No tightness is needed. Delete $n$ pairs and buy a drop of $b\le n$, choosing which $b$ pairs return after seeing one exterior selection. When the active clauses follow a forest, failure requires $n-b+1$ vertex-disjoint contradictory subtrees **for that same selection**. This gives a joint deletion test using small sets of actual contacts. It also yields a paid family with no nonempty tight exchange and another in which the chosen branches require both support losses to become reachable.

We use the notation and [common matching](SupportRectangles.md#1-a-common-matching-with-specified-roots) of the preceding note. The graph $G$ has safe cap $C$. For the price conclusions assume a minimum-marked first failure of order $M(C)+1$ and write $\Delta_b=M(C)-M(C-b)$. All returns are in the original graph.

## 1. Deletion size and return count are separate

Choose any nonempty set $B$ of matched columns. Put $n=|B|$, $W=B\cup M(B)$ and $F=G-W$. Each variable $v$ selects either $v$ (one) or $M(v)$ (zero). Choose the matching once. For any subset of variables actually used, impose the ambient predecessor implications **only between used variables**. The arc $M(w)\to M(v)$ gives $v\Rightarrow w$ in Boolean notation. A matched edge itself needs no clause.

Any resulting choice is internally safe. An internal forbidden set has a chosen mixed pair in that very set. Choosing both ends would violate the implication or use a matched variable twice. This argument requires no extension to the untouched part of $T$. Arcs created solely by endpoint deletions may guide the choice of branches but need not constrain a return in $G$.

For an intrinsically safe selection $R$ in $F-Z$, impose also the original crossing conflicts in $R\cup W$. A conflict meeting one return point forbids its value. A conflict meeting two forbids their joint choice. Ignore clauses using an unused variable or requiring both values of the same variable. Write $\Phi_R$ for the full formula before restricting its variables. It uses frozen original conflicts even when exterior edges lose tips. The formula is sufficient for safety and exact for the indicated implication menu. A different projection may permit other safe returns.

For $1\le b\le n$ let $L=C-b+1$ and $z=\Delta_b-2n$. If $|Z|\le z$ and every such $R$ of size at least $L$ admits a satisfiable restriction to $b$ variables, then $W\cup Z$ pays. Indeed $R$ would return $b$ points, contradicting the cap. Thus the residual rank is at most $C-b$ and its order at least $M(C-b)+1$. Here $b<C$ by the free roots. The case $n=b$ is the unrestricted version of [the balanced test](SupportRectangles.md#4-an-affordable-deletion-from-a-balanced-exchange).

**Quantifier check.** Every actual $R$ of size $L$ already defeats every $b$-variable choice by the cap. Hitting its complete supports is precisely the ordinary rank-deletion test. The extra leverage below is to replace the full exterior maxima by necessary local contradictions, then rule out their simultaneous activation. Separately affordable covers for different branches cannot be used as one deletion.

## 2. The packing theorem

Let $K\subset B$ be variables we agree not to use, $m=n-|K|\ge b$. Keep their points deleted as part of $W$. Fix a forest on the other variables. For the moment assume all binary clauses between distinct remaining variables of $\Phi_R$ follow forest edges. The forest can include unused edges. Units require no edges.

Call a minimal unsatisfiable induced set of variables a core. A core is connected since otherwise one could solve its proper components separately. For the formula on the $m$ variables let $\pi(R)$ be the maximum number of disjoint cores. Then
$$
 \max\{|J|:\Phi_R[J]\text{ satisfiable},\ J\subseteq B-K\}=m-\pi(R).
$$
Indeed the complement of $J$ must hit every core, and this is sufficient. For subtrees of a forest the minimum hitting number equals the disjoint packing number. Root each tree and take a remaining subtree whose highest vertex is deepest. Select that vertex and discard all subtrees containing it. Every remaining subtree is disjoint from the chosen subtree, since a subtree meeting it with no deeper highest vertex contains the chosen vertex. Iteration proves both bounds together.

Consequently a large $R$ forces at least
$$
                  q=m-b+1
$$
disjoint contradictions on the **same** $R$. Among $q$ such subtrees, the sum of their sizes minus one per subtree is at most $b-1$. For each $h\ge1$ at least
$$
               q_h=\max(0,q-\lfloor(b-1)/h\rfloor)
$$
have size at most $h$. In particular at least $[m-2b+2]_+$ different variables must have both alternatives individually blocked. If there are no binary clauses across variables, all $q$ must be individually blocked.

### Which forest can be used?

Take any first-discovery forest from the common matching, including arcs first reached after both losses. Remove the free roots and restrict to the proposed variables. **Reachability alone does not make this a clause forest.** One sufficient procedure is as follows.

* Choose $K$ meeting all off-forest ambient implication edges within $B$. One can instead retain any forest containing the remaining implications.
* For each off-forest pair of remaining variables, collect all exterior tips of triangles on one alternative of each. Delete their union $Z_0$ once, charging shared tips once. No other crossing conflict can supply a binary clause. A tip may also be ignored if its clause is already excluded by other retained constraints on those same variables.

Now $|Z_0|$ counts against $z$. Alternatively, for an obstruction test keep the actual extra edges activated by $R$ and choose $K$ separately for that $R$. The packing assertion holds for each such choice. It is invalid to count the drops from $K$ as returned points. If no useful forest remains, section 1 still applies and the hitting number of arbitrary cores is the exact number of variables that must be omitted.

When there is no nonempty ambient tight set, all matched points are already reachable. Conversely a point first reached with both losses was ambient unreachable. These are distinct regimes of the same test.

## 3. A joint affordable cover from local contacts

Fix the structural deletions $Z_0$ and a forest as above. Use any $h$ with $q_h>0$. Work in $F_0=F-Z_0$. Construct the following records, without requiring an exterior maximum.

1. Choose $q_h$ disjoint connected sets of variables of sizes at most $h$. On each, exhibit an unsatisfiable subformula of its induced clauses. Use permanent implications freely. For each distinct exterior clause used, choose one original conflict supplying it and record its exterior points.
2. Require the union $D$ of these exterior points to be intrinsically safe in $F_0$. Include every support $D$ together with one actual tip in $F_0$ for each selected edge of $D$. A tip can be shared. Disjointness is on variables only, never imposed on exterior points or tips.

A set $Z_1$ hits all these supports exactly when no such simultaneous local certificate survives in $F_0-Z_1$. Indeed a surviving support keeps its trigger selection safe, and conversely any surviving safe trigger selection has a surviving support. The original clauses do not change. Every large $R$ gives a certificate by section 2, with triggers inside $R$. Thus
$$
                |Z_0|+\tau(\text{joint supports})\le z                 \tag{1}
$$
suffices for descent. Failure of (1) is only a necessary obstruction in a first failure. Small triggers need not extend to a large $R$.

**Constructive upper bound.** For a subtree of size $s$, use at most $2s$ distinct units costing at most two exterior points each, and $4(s-1)$ binary clauses costing one each. Accordingly
$$
                 |D|\le t=8\min(m,hq_h)-4q_h.
$$
Starting in $F_0$, find a simultaneous certificate, delete its trigger points $D$ and repeat with witnesses recomputed. Stop when none exists. If $j$ rounds suffice and $|Z_0|+jt\le z$, this explicitly pays. One can charge actual union sizes instead. Conversely, whenever $|Z_0|\le z$, a first failure forces at least $1+\lfloor(z-|Z_0|)/t\rfloor$ successive certificates with disjoint trigger sets. Earlier tips need not be disjoint from later triggers. This is an upper bound from an actual deletion algorithm, not a claim that arbitrary fractional packing suffices.

For example, when $n=2b$, $K=\varnothing$ and $C-b\ge3$, the [four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs) pays the region itself. With no structural deletion, two simultaneously blocked individual variables are necessary in a forest, and $b+1$ are necessary in an edgeless variable graph. Whether their blockers can be supported together is essential.

## 4. A paid family with no tight set, and a branch requiring both losses

Use the [icosahedral numbering](forced_shores.py), $x=0,y=1$, $S=\{0,1,4,6,8,9,11\}$ and $T=\{2,4,6,7,9,11\}$. The module has rank six, $S$ survives erasing $01$, and $T$ is the only intrinsic top after opening $0,1$ and avoiding both tips. The free roots are 2 and 7.

Choose either starting construction.

* **Direct.** Use $r=7$.
* **Two losses.** Add new points $a,b',p,q'$ with edges $7a,0a,ab',1b',b'p,1p,pq'$. Add $a,p$ to $S$ and $b',q'$ to $T$. Match $a$ to $b'$ and $p$ to $q'$. Use $r=q'$. The edges $7a$ and $b'p$ are marked with unique tips 0 and 1 respectively. The two matched edges are bare. Thus the first new partner becomes reachable from 7 only after the first loss, the second only after both.

For each of $b\ge1$ disjoint blocks add a pentagon $z_0,\ldots,z_4$ in cyclic order and two arms
$$
                      r-l_i-u_i-z_i\qquad (i=0,1).
$$
Only $r$ is shared across blocks. All these edges are bare. Add $l_0,l_1,z_1,z_3$ to $S$ and $u_0,u_1,z_2,z_4$ to $T$. Match the two arms internally and $z_1,z_3$ to $z_2,z_4$ respectively.

The graph stays $K_4$-free. The new edges into the base do not liberate any old bare edge. The bare pairs in the optional construction contribute at most two, and each block contributes at most four by the two arm edges and the pentagon. The displayed $T$ attains $C=6+4b$ or $8+4b$ and $S$ remains safe after edge erasure. The old tips are unchanged. In any intrinsic top after opening both endpoints and missing the tips, equality is necessary in every piece. The old top is fixed. In the second construction 7 excludes $a$ and then $b'$ excludes $p$ by the two losses. In either construction $r$ forces both $u_i$, leaving $z_2,z_4$ as the only pentagon pair. Thus $T$ meets the overlap-maximization requirement.

The arm arcs start at $r$ and continue through $u_1$ to the matched pentagon pairs in sequence. There is no other entry from outside a block. In the direct case every column is reachable in the ambient projection, so **no nonempty ambient tight set exists**. In the second case all arms first become reachable with both losses, and the region of arms alone is not ambient tight since it omits the matched column of $r$.

Delete just the $2b$ arm pairs, leaving the pentagons. The variable graph is edgeless. A pair is completely blocked precisely when $r$ and its $z_i$ are selected. Every pair can be blocked individually on an intrinsic exterior trace. Yet the two $z_i$ of a block are joined by a bare edge. Thus no exterior selection blocks more than $b$ pairs, and one can always return at least $b$ points. Concretely return an $l_i$ when $r$ is absent, otherwise some $u_i$ with $z_i$ absent in each block. The cost $4b$ is paid. This tests adaptive choice on all traces. It does not claim that other direct deletions are expensive.

**A nonzero joint cover.** In just the first block change the contacts to $z_0,z_2$, take those two pentagon points in $S$ and $z_1,z_3$ in $T$, matched in that order. Equality still forces both arm partners and at most two pentagon points, neither from $S$, so $T$ still maximizes overlap. Both matched pentagon pairs are reachable from their respective arms. The exceptional block can now have two blocked pairs. A simultaneous certificate of $b+1$ blocked pairs exists by taking $r$, both exceptional contacts and one contact in every other block. Every such certificate uses both exceptional contacts. Deleting $z_0$ in that block hits all joint supports, so the local cover number is exactly one. For $b\ge4$ the cost $4b+1$ is paid by $\Delta_b\ge M(b)+b+1$ and $M(b)\ge4b-4$. This is a cover for small trigger certificates. The full exterior rank may already pay without it.

## 5. Remaining obstruction

In an actual first failure, every affordable choice of region, rank drop and forest reduction has to leave a single large supported selection carrying the required packing. Even the small trigger certificates have to resist the joint price (1). The examples are excluded and have unmarked vertices. The argument does not force a cheap cover for a general highly interacting region, and there may be no matched columns at all.

Run [forest_returns.py](forest_returns.py) with assertions enabled. The script compares direct maximization and core packing on 2,048 path and star formulas. It checks the fixed base, actual supports and all four reachability states, and exhausts 156 boundary traces across the two basic families at sizes one through three. At size four with both losses and the exceptional block it checks 216 traces, including eight failures all killed by the same contact. The arbitrary-width arguments and prices are paper proofs.
