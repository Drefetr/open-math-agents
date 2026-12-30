# Reorientation, live alternatives and genuine paths

**Result.** Reorienting the variables removes every binary charge in a balanced signed system. More generally a single matching computes the greatest number of disjoint genuine paths over all flips, with no pinning. The exact remaining variable cost is the vertex-cover minus matching gap on the graph of still available alternatives. Any shortfall against the required price forces distinct exterior triangle tips on inconsistent cycles sharing one forest.

Use the setting of [Directed returns](DirectedReturns.md). For $n$ matched pairs deleted as $W$, keep $m$ of their variables available and seek $b$ returns. Fix $Z$ with $2n+|Z|\le\Delta_b(C)$. In a first failure take one intrinsic safe selection $R$ in $G-(W\cup Z)$ of size $C-b+1$. Write $q=m-b+1$. A variable selects its zero or one alternative, or is omitted. Each clause source involves the indicated variables and zero, one or two points of $R$. A source disappears if any participant is discarded. Keep all sources, including parallel ones. Discarding selected points here leaves them in the graph as possible witnesses.

## 1. Signed balance and the joint price

Give a clause forbidding $(a,b')$ on distinct variables $i,j$ the sign $1\oplus a\oplus b'$. After renaming values by bits $f_i,f_j$ it is an implication exactly when $f_i\oplus f_j$ equals the sign. Units change names with their variables. The signed multigraph is balanced precisely when all cycles have even sign sum, including cycles of two parallel edges. Necessity follows by summing the equations. For sufficiency propagate from one root per spanning tree and check the remaining edges.

The support of a cycle consists of its variables and the selected exterior tips of its particular binary sources. A permanent source contributes no tip. Write $K,Y$ for discarded variables and contacts respectively. They hit all odd-sign cycle supports exactly when the residual signed system is balanced. Each choice of sources around a cycle counts, so deleting one tip does not suppress a parallel source.

Let $\mu$ be the minimum total cost of discarded variables and contacts needed for satisfiability. With $p(K,Y)$ the directed path packing after balancing the residual system,
$$
 q\le\mu\le\beta=\min_{K,Y\text{ hitting all odd-sign cycles}}
                  \{|K|+|Y|+p(K,Y)\}.                             \tag{1}
$$
The first inequality is the return count. For the second use the [directed path cut](DirectedReturns.md#1-keep-every-implication) on the remainder. Any additional variable cut preserves balance. Thus $\beta$ is the exact minimum cost of requiring both balance and satisfiability. In particular the same deletion is never charged twice. For a balanced initial system $\beta=\mu$, and with $Y$ fixed only one flow is needed in that case. In general enforcing balance can overcharge even if one optimizes the joint deletion.

## 2. Compute the best genuine paths without choosing flips in advance

First fix the exterior selection without any further discards. Write $d$ for the minimum number of omitted variables. Create the graph $L$ of **live alternatives**.

* Start with two vertices per variable. Remove each value forbidden by an active unit.
* Join the two values of a variable if both remain. Join the two forbidden values of every binary clause whose two indicated values remain.

A permissible partial assignment is exactly an independent set of $L$. Units are unconditional while $R$ is fixed, even when another variable is omitted. Put $l=|V(L)|$, $h=$ the number of variables with both values live and $z=$ the number with neither live. Then $m-l=z-h$ and
$$
             d=m-\alpha(L)=m-l+\tau(L).
$$

For any flip vector retain all units and just the binary clauses converted to implications. Let $p^*$ be the maximum disjoint path count in these subsystems over all flips. These are paths of actual clauses: no binary clause has been strengthened to a unit.

**Matching theorem.**
$$
 \boxed{p^*=z+\nu(L)-h,\qquad d=p^*+\tau(L)-\nu(L).}               \tag{2}
$$

Start with the matching $M$ of the $h$ within-variable edges. Every unmatched live vertex is the sole live alternative of a forced variable. A maximum matching differs from $M$ by alternating components, including exactly $\nu(L)-h$ augmenting paths for $M$. A component favouring $M$ would contradict maximal cardinality of the other matching. Each augmenting path uses both values of every internal variable and one forced value at each end. Therefore these paths are disjoint on variables as well as alternatives.

Traverse one such path. Rename the starting forced value one. At the next variable give the incoming forbidden value name zero, so the edge represents an implication in the traversal direction. At each internal variable the matching edge takes us to its other value, now named one. The final forced value is named zero. No variable repeats and different paths can be oriented simultaneously. Adding the $z$ doubly forced variables as zero-length paths proves the lower bound.

Conversely, in any disjoint directed packing, shorten a path at an internal forced point. A forced one can start the suffix and a forced zero can end the prefix. A doubly forced point suffices by itself. Continue until every positive-length path has only two-live internal variables and singly forced ends. The forbidden pairs on its arcs are live and give an augmenting path after inserting the internal matching edges. The positive paths augment simultaneously. This proves the reverse bound and (2).

In particular if $L$ is bipartite, matching and cover duality gives the exact variable price without pinning. Even a nonbipartite $L$ can have $\tau=\nu$. Full signed balance implies bipartiteness by colouring the alternatives by their renamed values. The reverse need not hold since units can remove the very values that created a parity conflict.

For the **mixed** price recompute $L_Y$ after every proposed exterior discard $Y$: a lost unit can revive an alternative. Exactly
$$
       \mu=\min_{Y\subseteq R}\{|Y|+m-\alpha(L_Y)\}.
$$
One must not treat the original set of live values as fixed for this equality.

## 3. Price only the remaining odd cycles

There is a one-sided use of the original live set that **does** survive exterior discards. Remove any set $D$ of live alternatives, discard selected points $Y$, and keep the remaining alternatives of $L$ without reviving any. Remove binary edges whose every source was lost. Always retain within-variable edges between surviving values. Call this graph $L'$. If it is bipartite, an independent set of size $l-|D|-\nu(L')$ can return with $R-Y$. Therefore
$$
 \boxed{|D|+|Y|\ge q-p^*+\nu(L)-\nu(L').}                         \tag{3}
$$
Indeed $|Y|+m-l+|D|+\nu(L')$ pays for a feasible partial assignment. The same bound holds if $L'$ merely has equal cover and matching numbers. Taking $D$ as both live ends of a variable is unnecessary when one alternative suffices. Formula (3) counts discarded **options** as a sufficient cost, not a mandatory deletion of their variables.

For bipartiteness the relevant supports are now odd cycles in $L$ with one source per edge, counting options and actual tips. Thus if $p^*<q$, even after removing the values already killed by units there must be frustrated interactions. The matching loss in (3) makes removing a matching-critical alternative less effective than its raw count suggests.

## 4. Distinct tips on cycles sharing one forest

Retain the binary sources with both indicated values live, now on the **variable** vertices. First span each component of the original sign-zero graph by a tree of its edges. Extend these trees to a spanning forest of the whole retained graph. Propagate flips along this forest. Every original sign-zero edge agrees, including every permanent implication. Each disagreeing chord has original sign one and an actual exterior triangle source. Its forest path plus that chord has odd sign sum. A parallel edge may supply the path.

Let $\mathcal B$ record the two indicated live options and the tip of each disagreeing source. A cover by options and tips makes the remaining live graph bipartite: colour by the propagated flips, retaining only the old live values as in section 3. Hence
$$
                           \tau(\mathcal B)\ge q-p^*.
$$
For **any** assignment of each triple to either one of its options, bipartite matching between assigned options and tips yields at least $[q-p^*]_+$ distinct pairs. The assigned options can even be made distinct on **variables** by choosing the corresponding variable as the left vertex instead.

In the variable version, after dropping $K,Y$, keep all original units on retained variables and all surviving binary clauses. Remove clauses rendered redundant by these original units, since a forbidden endpoint is already unavailable whenever its variable is used. All other clauses are implications under the propagated flips. A path packing in this reduced formula has size at most $p^*$: each path occurs in the corresponding implication subsystem of the original formula. A path cut then suffices for a feasible partial assignment with $R-Y$, even though some units were kept artificially. Thus $|K|+|Y|+p^*\ge q$. This proves the variable version. Each matching distinguishes only the assigned ends. Repeated other ends are allowed.

**Common deletion record.** Write $p=\min(q,p^*)$. On the same $R$ take $p$ genuine variable-disjoint paths and $q-p$ disagreeing chords with distinct assigned variables and distinct tips, together with their shared forest paths. The orientations witnessing the genuine paths need not equal the forest orientation. There are at most
$$
                  m+3p+(m-1)+(q-p)=2m-1+q+2p
$$
trigger points: at most $m-p$ path arcs and $4p$ unit contacts, at most $m-1$ forest edges, and one tip per chord. When $p=q$ omit the forest entirely. Different paths and cycles may share contacts.

To test a common deletion, list such records for all $0\le p\le q$ on intrinsically safe trigger sets in $G-W$. For the cycle part require the displayed option values live under the triggers and the displayed forest paths to have parity opposite to their chords. There is no need to assert that this forest remains spanning on a larger selection. Retain every support by adding actual witnesses for edges of the trigger set. Any large survivor supplies such a record: shrinking to its triggers preserves the displayed clauses and cannot kill live values. Thus a deletion hitting all supports at cost at most $\Delta_b(C)-2n$ pays, by the [joint support argument](ForestReturns.md#3-a-joint-affordable-cover-from-local-contacts). These records need not individually certify infeasibility of the original formula. They are necessary for a large survivor.

## 5. Sharpness and overpayment in one construction

In the [vertex-cover construction](DirectedReturns.md#5-why-the-endpoint-optimization-remains-substantive), all zero alternatives $u_i$ are forbidden by units. The live graph is exactly the input graph $F$ on the $v_i$. Thus $p^*=\nu(F)$ and $d=\tau(F)$. For bipartite $F$ the signed system itself balances, and the entire charge is recovered by genuine paths.

Here is a version separating the prices by arbitrarily much. On disjoint index sets use $r\ge1$ pentagons of type one and $s\ge0$ pentagons of type zero. Keep all the paths, the independent point set $P$ of contacts and the complete bare join to the independent set $H$ from that construction. Type one puts its pentagon edges and their individual tips on the $v_i$ as before. Type zero puts them on the $u_i$ instead. With $n=5(r+s)$ take $a=2r+5s$, the independence number of the type-one graph including the other indices as isolates. There are $n$ tips overall. Use $|H|=n+a$ and the same selections $T,S,R$ as there.

The path edges remain bare and all added triangles have exactly their designated tips. The order proof still gives cap $6+2n+|H|$. With any contact selected, $H$ is excluded, each selected $u_i$ costs its own $z_i$, and induced type-one edges on the selected $v_i$ cost distinct tips. Ignoring the extra type-zero losses only weakens this upper bound. Without contacts the old paired bound applies. The extended $T$ is safe after opening the endpoints because the $u_i$ pentagons are triangle-free and their tips remain. The original overlap proof still forces all $d_i$ and excludes all $v_i$. The extended $S$ survives edge erasure. The same large $R$ survives the region deletion. No new internal implication on the region is required, since the type-zero triangles use tips outside the comparison selections.

All variables are forced to one. Each type-one pentagon contributes two genuine paths, but costs three omissions. Each type-zero pentagon is already satisfied and contributes nothing to the live graph except isolated one alternatives. Consequently
$$
           q=3r,\qquad p^*=2r,\qquad \mu=d=3r,\qquad \beta=3r+s.
$$
For the mixed equalities the rank lower bound gives $3r$, attained by covering the type-one edges. This cost is also necessary on those components alone, since the other components need no payment for satisfiability and have disjoint sources. Each type-zero cycle costs one additional object for balance even if contact deletions are allowed. Thus forcing signed balance can overpay by unbounded amounts, whereas the genuine residual gap $r$ is also unbounded.

This family cannot be a minimum-marked first failure. Deleting $P\cup H$ still drops at least $|H|$ ranks for cost $2|H|+3r$, paid by the inherited four-point step. Its purpose is to separate the local tests.

## 6. Scope and checks

The remaining price after optimizing genuine paths is a matching gap on **live** conflicts. The proof does not bound that gap away in first failures or force an affordable common cover. In particular a frustrated cycle of the unpruned signed system alone need not obstruct a single return.

Run [signed_returns.py](signed_returns.py) with assertions enabled. It compares direct omission, every flip and the live matching formula on 3,000 states arising from 375 deterministic labelled systems, including parallel sources. It also checks the witness graphs and exterior clauses of the two-pentagon example. The general results are paper proofs.
