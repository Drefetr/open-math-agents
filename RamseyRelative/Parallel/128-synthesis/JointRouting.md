# Choosing exterior contacts simultaneously

**Result.** For a fixed internal return system, the minimum exterior deletion cost for installing all required edges bare is a minimum of transversal numbers of implication certificates. The index set depends only on the return positions. For one pair there are just three cases, regardless of the exterior order. A deleted tip can discharge an obligation without deleting either endpoint. The price can grow arbitrarily even for a single pair with triangle-free neighbourhood links that are matchings.

## 1. What is being optimised

Use [Exterior edges, sections 1 and 2](ExteriorEdges.md). In one first failure of order $M(C)+1$ take disjoint return parts $D_i$, their union $D$, total return $0<r<C$, exterior $O$ and budget $b=\Delta_r(C)-|D|$. Freeze the original forbidden pairs and triangles or the single rank-$C$ relaxation there. Keep a satisfiable internal avoidance formula as in that paper. This includes fixed projections of internal constraints between parts. A mixed constraint with two internal positions from different parts can optionally be projected onto them in advance. Discard constraints exceeding any part's return size. Leave **all other mixed projections open**.

Call the internal positions labels. Remove labels whose avoidance unit alone is impossible. Join two remaining labels in $Q$ if avoiding both is inconsistent with the base. Any independent label set can be avoided simultaneously. Indeed close its units under base implications. A contradiction comes from at most two units, and a consistent closure can overwrite a satisfying assignment on the forced variables since the negation of each newly false literal forces its clause mate. Now use the part avoidance guarantees. For [paired shores](PathPayments.md), labels forcing one conflict with labels forcing zero exactly along directed reachability, including length zero. Thus $Q$ is then bipartite even with unrestricted internal implication width.

Delete $Z\subseteq O$ and put $H=G[O-Z]$. Choose lists $L_x$ of remaining labels. A surviving open mixed constraint must have some exterior point $x$ listing some internal point of that constraint, **unless its exterior pair is bare in $H$**. Require each list independent in $Q$. Require the following edges, including any already present, to be bare in $H\cup E$:
$$
 xy\in E\quad\Longleftrightarrow\quad x\ne y,\quad
 (L_x\times L_y)\cap E_{\rm ord}(Q)\ne\varnothing ,
$$
where edges in the product test are ordered both ways.

Then an intrinsically safe exterior set activates an independent union of lists. No new triangle is created, so ignored bare exterior pairs stay bare, the graph remains four-clique-free and original exterior safety holds. Returning $r$ points gives cap at most $C-r$ on the output. Consequently the minimum feasible $|Z|$ is at least $b+1$ in a first failure. Exactness below concerns this installation rule. It does not require that every valid return arise by this rule.

## 2. A relation on labels suffices

Use symmetric relations with Boolean composition written by juxtaposition. Take a subset of labels and a symmetric relation $B$ on it containing all its loops. Restrict $Q$ to the subset. Allow precisely templates satisfying
$$
 B\cap Q=\varnothing,\qquad (QB)^3\text{ has empty diagonal}.               \tag{1}
$$
The empty subset is allowed. Lists may use only these labels. Use Boolean variables $l_{xv}$ for membership, interpreting absent labels as false.

* For each open obligation impose the disjunction of its possible memberships. A bare crossing pair gives one, a triangle gives at most two. An empty clause means failure.
* At one point forbid any two memberships whose labels are unrelated in $B$.
* At distinct points $x,y$ having a common neighbour in $H$, forbid simultaneous labels related by $Q$.
* Across each edge $xy$ of $H$, forbid simultaneous labels related by $QBQ$.

**Theorem.** Feasibility at $Z$ is equivalent to satisfiability of at least one of these 2-CNF formulas. A template can allow co-occurrences never used by its solution.

Indeed the second rule makes each list independent. A triangle containing a required edge and two old edges violates the common-neighbour rule. Two required edges meeting at a point with the third edge old violate the last rule, since the two labels at the meeting point can differ. Three required edges give the forbidden closed walk in (1). This exhausts the possibilities even for old required edges.

Conversely use the actual labels and relate two whenever some list contains both. Each $B$ step of a forbidden walk could be realised at a point. The three points would be pairwise distinct by $B\cap Q=\varnothing$, and would form a required triangle. Likewise a $QBQ$ witness across an old edge has its middle step realised at a third point, again distinct by independence. Both are impossible. The remaining rules hold immediately. This proves necessity without assuming distinct labels at different points or a bound on list size.

For a single pair $Q=K_2$ only the two one-label templates and the full identity are needed. In the latter case the points carrying each label must form an independent set in $H$, and opposite labels cannot share a neighbour. If both labels are used these restrictions are necessary. If one is unused the corresponding one-label template drops the independence requirement.

## 3. Exact price before deleting anything

For each template write its formula on $O$ once, tagging clauses with sets of exterior vertices. Tag one-point restrictions by that point and old-edge restrictions by the ends. Repeat common-neighbour clauses once per witness, tagging all three points. Tag positive clauses with one exterior point by that point. For a triangle with two exterior points $x,y$, repeat its clause **once per common neighbour in $G[O]$**, tagged by the ends and that neighbour. There are no copies if the pair is already bare. This is the only place where an obligation can disappear while all its own exterior points survive.

Deleting $Z$ removes exactly the copies whose tags meet $Z$, up to unused variables. For each empty clause record its tag. For each literal and two simple implication paths between it and its negation in opposite directions, record the union of their clause tags, keeping the chosen copies. Call the resulting family $\mathcal U_B$. Then the exact minimum price is
$$
             \boxed{\displaystyle \min_B \tau(\mathcal U_B)}.             \tag{2}
$$
In fact a surviving record is a contradiction, and every unsatisfiable residual 2-CNF has such a record by the strongly connected component criterion. Thus (2) reoptimises every projection after a common deletion. It does not sum costs over templates. In particular each template in a first failure must have transversal number above $b$. For a fixed template and proposed deletion only an implication graph test is needed. Optimising the transversal or choosing a general template may still be expensive.

## 4. What even a single pair can encode

Take any bipartite constraint graph with nonempty sides and a bit at each index. Forbid arbitrary bit combinations across its edges. Make a pair $u,v$ joined by a bare edge. At each index $i$ make an edge between positions $x_i^0,x_i^1$, both adjacent to a private tip $t_i$ and to the pivot for its side ($u$ or $v$). For each forbidden combination add a private degree-two point joined to its two positions. Add no other edges.

The only triangles are the position edges with their tip or pivot, so the graph is four-clique-free. Each position edge requires at least one endpoint to list its pivot. Both labels occur, so adjacent positions cannot both list that pivot. Opposite chosen positions share a neighbour in the exterior exactly for forbidden combinations. Conversely list only the chosen positions. Thus zero cost is equivalent to satisfying the entire bit system.

Take any even cycle of length at least four and impose equality except for one inequality. Take $a$ disjoint such cycles sharing only the pivots in the construction. Price (2) is **exactly $a$**. Each untouched cycle still forces a contradiction. Delete one private tip per cycle and its position edge becomes bare. Leave both positions unlabelled there and solve the remaining paths. No remaining forbidden combination is selected. Changing the inequality to equality gives price zero, although fixing inconsistent projections in each cycle in advance still costs at least $a$.

These are controls for the mechanism. In fact every private tip has degree two and its closed neighbourhood costs three, so it violates the singleton return price. Indeed $C\ge2$ here, and gluing the extremizers for $C-1$ and one gives $\Delta_1(C)\ge3$ by [the adjacent classes argument](AdjacentClasses.md). The construction cannot supply a first failure. The unresolved step is to force a choice of return parts and template with a common transversal within budget at Ramsey order, or recover the outstanding conflicts by [path payments](PathPayments.md).

[Checks](joint_routing.py) compare the three triangle tests with direct installation and exercise the supported cycle construction.
