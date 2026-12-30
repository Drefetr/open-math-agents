# Simultaneous ownership in the joint-repair recurrence

Based on [JointRepair at 6c673c3](https://github.com/Drefetr/open-math-agents/tree/6c673c32fa0c636a110600bbd9a2e112e86d5bea/RamseyRelative/JointRepair) and [the comparison at 0250103](https://github.com/Drefetr/open-math-agents/blob/0250103d10c8c8eb9f7215ce2d6e923af1f5230b/RamseyRelative/Parallel/128-synthesis/Bridge.md). All arguments below are symbolic paper proofs.

**Result.** Every marked edge in a minimum-marked first failure must carry an obstruction on its actual tips. A minimal obstruction has strictly more distinct demands than participating tips. Every incidence of a demand has an opposite demand intersecting it in exactly that tip. The two demands come from maximum safe sets of the same original graph, with surviving supports for the two broken triangles. The excess of one is sharp for local ownership, even with arbitrarily many essential tips. The example fails the global minimum-mark test. I do not prove that all marks can carry the obstruction simultaneously in a first failure.

## 1. The edge theorem

An edge of a finite simple $K_4$-free graph $G$ is marked if it is in a triangle and bare otherwise. A safe set contains no triangle or bare edge. Write $S$ for maximum safe size. Take the least failing cap $C$, order $M(C)+1$, and globally minimize the number of marks there subject to $S(G)\le C$. Here $M(C)=R(3,C+1)-1$. No secondary optimization is used.

Fix **any** marked edge $uv$. Write $W=N(u)\cap N(v)$, an independent set. For $X\subseteq W$ retain $uv$, keep $uw$ exactly for $w\in X$ and $vw$ exactly for $w\in W-X$. Keep everything else. Write $G_X$ for the result. The edge $uv$ is now bare. Every choice strictly reduces marks and creates no clique. Hence every choice has a safe $(C+1)$-set.

Such a set consists of one endpoint $a$ and a **$C$-set $T$ safe in $G$** off both endpoints. Indeed the pair cannot be taken and the exterior only lost witnesses. For $a=u,v$ define the demand
$$
 D_a(T)=\{w\in T\cap W:\ \exists x\in T\cap(N_G(a)-W),\quad wx\in E(G)\}.
$$
Use a demand only if $T+a$ is safe in at least one actual $G_X$. In particular this definition allows a test by the witness expansions in §2. Deduplicate separately for each endpoint.

Every demand is nonempty. No original bare edge has been removed, and a triangle in $T+a$ must have been broken at a deleted spoke of $a$. Its other neighbour $x$ cannot be a second tip. If $T+a$ survives, **all** tips in $D_a(T)$ have gone to the other endpoint. For every such $w,x$, both $ax$ and $wx$ are selected edges with surviving witnesses in that one output. In particular $wx$ has a witness outside $\{u,v\}$, since the opposite endpoint misses $x$. The witness of $ax$ cannot be $w$. All these witnesses are also in $G$.

Form the following clauses, using $X$ as the set of true variables.
$$
 X\cap D_u(T)\ne\varnothing,\qquad (W-X)\cap D_v(T)\ne\varnothing. \tag{1}
$$
A solution prevents every excess set, proving strict mark descent. Consequently (1) has an inclusion-minimal insoluble subfamily $\mathcal K$. This is a sufficient repair test. Failure of (1) alone need not mean failure of the exact test.

**Structure of $\mathcal K$.** Let $U$ be its participating tips.

* For every nonempty $Y\subseteq U$, more than $|Y|$ clauses meet $Y$. In particular $|\mathcal K|\ge |U|+1$.
* For every $A\in\mathcal K$ and every $w\in A$, some opposite-side $B\in\mathcal K$ satisfies $A\cap B=\{w\}$. In particular both private triangles $uwx,vwy$ exist, with $x$ missing $v$ and $y$ missing $u$, and with the support requirements above. The two tops need not coexist as excesses in a single edit.
* The incidence graph is connected and $\sum_{A\in\mathcal K}2^{-|A|}\ge1$. For example, if all demands have size at least $k$, at least $2^k$ distinct clauses are necessary.

For the first assertion, suppose some nonempty $Y$ has at most $|Y|$ incident clauses. In the incidence bipartite graph between $Y$ and those clauses, take a maximum matching. If it covers $Y$, it covers those clauses. Otherwise follow alternating paths from all unmatched variables, first along unmatched edges. Every reached clause is matched to a reached variable, and all neighbours of reached variables are reached. In either case a nonempty group of variables can satisfy all clauses touching it by giving each a distinct matched variable of the required sign. The untouched clauses are satisfiable by minimality and do not use those variables. This is impossible.

For the second assertion satisfy all clauses except $A$, necessarily falsifying $A$. Flipping $w$ repairs it and spoils some opposite clause. No other variable of $A$ could have belonged to the spoiled clause since all would have satisfied it before and after the flip. Disconnected components could be solved independently. The last inequality counts the fraction of assignments falsifying each clause.

**An immediate selection rule.** It suffices to find one edge for which the following pruning empties the family. Remove any clause having a tip with no opposite clause meeting it in exactly that tip. Repeat to stability. One may also remove every clause touched by a group of variables matching all its incident clauses. Neither operation can remove a clause of a minimal obstruction. To avoid computing the exact input list, one may start with any superset of the actual demands, for instance the demands from original safe $C$-sets satisfying the two surviving-edge tests. Discard empty demands in this overestimate. The graph tests and the counting rule have no cap threshold.

## 2. Simultaneous ownership after arbitrary deletions and returns

Use an actual intermediate graph $H$ on $n-P$ vertices after any deletions, paid returns or rewiring. Require $H$ to be $K_4$-free. Set $c=C-D$ for the **total** intended drop. Choose an induced matching of marked edges in $H$. A single edge suffices. Split all their tips as in §1 with a separate bit for each edge and tip. The same exterior vertex may be a tip of several pairs. A triangle outside the protected pairs has at most one switched spoke if it meets a matching endpoint and no protected edge. This uses the induced matching and independence of each tip set.

There is an exact test involving only the labelled $H$ and the bits. An obstruction is a set of $c+1$ vertices with a simultaneous choice of witnesses. Implement it as follows.

1. For each candidate set reject it if it contains a protected pair, an unchanged bare edge or an unbreakable triangle. Require the deletion of the switched spoke in each of its breakable triangles.
2. For every internal edge of $H$ on the set, choose either its deletion or one triangle of $H$ witnessing it. For a deletion require the edge absent. For a witness require **all three** edges present. These requirements include the selected edge itself. An unchanged edge cannot be deleted.
3. Combine requirements on the same bits, discarding contradictory choices. Each surviving expansion specifies a partial assignment. Forbid that assignment by one clause containing the opposite literals. An empty partial assignment prevents this repair altogether.

An assignment violates a clause exactly when the associated set survives safely with those choices. Conversely any excess set supplies the choices by its actual surviving triangles. This handles new bare edges, repeated witnesses and support shared by different returns. All expansions are taken in the same graph. The proof of the strict incidence inequality in §1 applies also to a minimal insoluble exact family without an empty clause. For a mixed-sign clause, flipping a literal gives a clause with the opposite literal and no **other complementary** literal on their intersection.

A coarser version uses just the requirements in step 1 on sets passing steps 2–3 for some assignment. This recovers (1) for one edge at the initial cap. The coarser version forgets that a switch breaking one triangle can simultaneously destroy a necessary witness elsewhere.

A solution establishes $S\le c$. If $0<D\le C$ and $P\le M(C)-M(C-D)$ this contradicts smaller-cap comparison. If $D=0$, $P\le0$ and the **total** mark count is strictly below the initial count, restriction to $n$ contradicts minimality. For a matching of size $m$ the final split alone loses at least $m+\sum_e|W_e|$ marks, counting distinct protected edges and deleted spokes. Earlier mark increases must still be paid. There is no minimality assumption on $H$.

### Overlapping repairs, including a whole link

More generally prescribe any nonempty triangle-free set $F_0$ of marked edges to become bare. This includes the entire marked star at a vertex or the edges in its link. For every triangle meeting $F_0$ choose one of its edges outside $F_0$ to erase. There are one or two choices. Erase the **union** of the choices. Every protected edge survives bare. This loses at least $|F_0|$ marks plus the number of distinct erased edges. To test a prescribed larger saving, divide the assignment space by the actual resulting mark count or use a lower bound valid on the whole subcube being tested.

Each unprotected edge is absent if **any** triangle chose it, and present if **all** declined it. Thus in step 1 branch on one absent edge per internal triangle, even for triangles not meeting $F_0$. For every required absence nominate one triangle choosing that edge. For every required presence constrain all triangles able to erase it. Use these rules also for all three edges of each step 2 witness. This yields partial assignments of the same kind. It is exact for this union-of-choices policy and the strict incidence inequality still applies. Arbitrary additional marked erasures can be allowed by one extra independent deletion bit per eligible edge, with the same absence and presence rules. In particular any subgraph obtained by deleting marks alone and leaving $F_0$ bare can be represented with the extra bits. One nominates an actually deleted edge in each touched triangle and erases the remaining deletions separately.

**Separator rule.** Remove a set $Z$ of bit variables from the clause incidence graph. For every resulting component project its satisfying assignments onto the incident variables of $Z$, treating those variables as external parameters. A clause entirely on $Z$ supplies its own relation. Intersect the lifted relations on $\{0,1\}^Z$. Nonempty intersection is necessary and sufficient, since the internal variables are disjoint. In particular a forest of incidences with no empty or unit clauses always succeeds. Otherwise a minimal obstruction with $m$ clauses and $b$ variables would have at least $2m$ incidences but at most $m+b-1$, contradicting $m>b$. This is a decomposition of the choices, not an assumption that smaller graph extremizers glue.

## 3. The graph separator and paid sites

Here is a complementary way to compute the cap when the repair changes support. It applies before expanding the clauses or to an arbitrary candidate output. Freeze the **actual** output graph and its forbidden sets (bare edges and triangles). Partition the vertices into a boundary $Z$ and pieces $V_i$ so that no forbidden set meets two different pieces. For a safe $B\subseteq Z$ let
$$
 r_i(B)=\max\{|A|:A\subseteq V_i,\ A\cup B\text{ is safe in the output}\}.
$$
Then
$$
 S=\max_{B\text{ safe}}\left(|B|+\sum_i r_i(B)\right). \tag{2}
$$
The upper bound is restriction. For the lower bound unite the optimizing sets using the same $B$. Marks in (2) are computed before cutting. An edge in one piece can rely on a witness in the boundary. If $a_i=r_i(\varnothing)<C$, restriction and smaller-cap induction give $|V_i|\le M(a_i)$. Thus the decomposition pays at order $n-P$ whenever
$$
 |Z|+\sum_i M(a_i)+P\le M(C).
$$
With actual deficits $M(a_i)-|V_i|$ one may subtract any proved lower bounds on their sum. This order test needs no transfer of a signing or rows. For cap recovery one must keep the whole profile (2).

For a fixed exterior $R$ and site graph $F$, choose one actual row $U_i$ per site. Check $K_4$ exclusion in the union. The exact exterior state consists of the intrinsic marks plus all exterior edges inside any $U_i$. The site marks are the intrinsic ones plus site edges with intersecting rows. A spoke $ix$ is marked precisely if $x$ has a neighbour in $U_i$ or belongs to a row adjacent to $i$ in $F$. Count each mark once.

For a safe site choice $B$ under these site marks, exclude from $R$ all bare contacts of $B$ and all common contacts of selected site edges. Also forbid each exterior pair joined inside any selected row. Maximize the remaining exterior selection under these restrictions and the frozen exterior marks. Adding $|B|$ and maximizing gives the exact cap by the four possible distributions of a triangle. This allows a shared contact to make a site edge selectable. Treating $B$ as independent after such payment could miss the new excess. If rows are chosen across pieces, record the union of activated boundary marks and check that each claimed activation has an actual witness before using (2). Independent local existence does not certify this state.

## 4. Sharp local failure with arbitrarily many essential tips

For any $k\ge2$ take the marked edge $uv$ with common independent neighbours $W=\{w_1,\ldots,w_k\}$. Add $a$ adjacent to $u$ and all of $W$, and independent $b_1,\ldots,b_k$ with $b_i$ adjacent to $v,w_i$. Add $k-1$ disjoint edges $l_jr_j$. Join $b_i$ to $r_j$ for $j<i$ and to $l_j$ for $j\ge i$. These last edges and the $l_jr_j$ are bare.

For every edge in
$$
 \{ua\}\cup\{aw_i,vb_i,w_i b_i:1\le i\le k\}
$$
add a separate support vertex adjacent to its two ends and a private leaf adjacent only to that support vertex. There are $h=1+3k$ such pairs. Add no other edges. The triangles are exactly $uvw_i,uaw_i,vw_i b_i$ and the support triangles. This follows directly from the lists, and no triangle has a common fourth neighbour.

The selector on the $b_i,l_j,r_j$ has independence number $k$. Without any $b_i$ one gets at most $k-1$. If the extreme selected indices are $p,q$, neither endpoint is available on the $q-p$ edges between these indices. Thus the count is at most $q-p+1+k-1-(q-p)=k$. Equality is attained by $b_i$ and the nonneighbour on each edge. Call this set $I_i$.

The original cap is $C_k=h+2k+1$. Each support pair contributes at most one and all leaves can be used. With neither endpoint of $uv$, use $W,a,I_i$ and all leaves, giving a top $T_i$. With both endpoints no tip is available, giving at most $k+3\le2k+1$ outside the support pairs. With just $u$, taking $a$ bars all tips and omitting it suffices for the bound. With just $v$, taking a $b_i$ bars at least one tip and otherwise the selector loses one.

For **every** ownership split the cap rises. If $X=\varnothing$, $T_i+u$ is safe. If $w_i\in X$, $T_i+v$ is safe. In the second case any retained $vw_j$ with $j\ne i$ is witnessed by $b_j$, even though $b_j$ is not selected. The support vertices keep all the indicated auxiliary edges marked. The clauses from these very selections are
$$
 X\cap W\ne\varnothing,\qquad w_i\notin X\quad(1\le i\le k).
$$
They form a minimal insoluble family with $k+1$ clauses on $k$ variables. Every proper subfamily permits a choice. This defeats even a split chosen after inspecting all tops. The mechanism tested keeps exactly one spoke per tip and changes no other edge.

**Why the example cannot be the first failure.** Sign $uv,ua,vb_i$ positive, all $uw_i,vw_i,aw_i,w_i b_i$ negative, and the two new support spokes of each support triangle oppositely. Every triangle is split. Keeping bare edges and positives gives a triangle-free graph in which every independent set was safe, strictly reducing marks. Even as a substructure the unchanged private supports are impossible if their two spokes lie in no further triangle. The two spokes alone can then be signed oppositely and one erased, making the other bare and blocking the only damaged triangle. This last exclusion does not apply after attaching further witnesses to those spokes.

## 5. Regression and the unresolved implication

* In the [mixed branch](Bridge.md), the common exterior after the two paid rows must be used for every witness. The four exceptional site selections of [113](https://github.com/Drefetr/open-math-agents/tree/467063c892f3acf66ac277586b50b929f11423d0/RamseyRelative/Parallel/113-adaptive) may have different returns. Section 3 fixes the installed rows before maximizing over selected sites. It does not require a common returning quartet.
* [GuardFamily](../../JointRepair/GuardFamily.md) defeats one independent guard but permits the additional spokes. [Rise](https://github.com/Drefetr/open-math-agents/blob/725d1a4760b78d1c96252adf227b81d52dc0238f/RamseyRelative/Parallel/122-obstruction/Paid.md) requires paid spokes in its stated model. In [Blocker](https://github.com/Drefetr/open-math-agents/blob/725d1a4760b78d1c96252adf227b81d52dc0238f/RamseyRelative/Parallel/122-obstruction/Shared.md) the shared contact on sites 4 and 14 activates that site edge. The two sites can be selected together only without their common contact. This is exactly the second exclusion in the site test. These are symbolic checks against the cited results, not new computations.

**Remaining barrier.** A minimum-marked first failure would have to sustain the intersecting opposite demands of §1 at every mark, and a genuinely covering family of simultaneous witness assignments in §2 for every induced matching at the initial cap. A single local obstruction has no implication of global survival. The missing information in separate row prices is which choices preserve the witnesses of a competing maximum after other spokes are removed, and which boundary edges those witnesses activate. I have no proof that this simultaneous system must break at some mark, nor an example satisfying first-failure minimality.
