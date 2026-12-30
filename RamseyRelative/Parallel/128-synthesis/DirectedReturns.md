# Directed paths at arbitrary permanent width

**Result.** The implication subsystem has an exact path min-max theorem. The full variable deletion cost is the **minimum** path packing number after choosing one end of each same-value clause to constrain. This gives a width-free joint deletion test. The minimization is essential, and the same-value clauses can encode vertex cover on an arbitrary triangle-free graph even on a large supported exterior selection.

We use [adaptive matched returns](ForestReturns.md) and [the contact charge](WidthReturns.md). Delete $n$ matched pairs $W$, allow $m$ of their variables for returns, and aim for $b$ points, $1\le b\le m\le n$. For the first-failure conclusions assume $2n+|Z|\le\Delta_b(C)$ and fix **one** intrinsically safe $R$ of size $C-b+1$ outside $W\cup Z$ in the residual graph. Put $q=m-b+1$. Actual return conflicts are frozen in $G$.

## 1. Keep every implication

A variable chooses its column at one and its matched partner at zero. Use the induced-clause convention: an omitted variable removes every clause requiring it. A permanently forbidden mixed pair gives an implication. An exterior triangle forbidding $(1,0)$ gives the same implication, and one forbidding $(0,1)$ gives the reverse. Retain every such arc and all exterior units in $D$. Call the forced-one and forced-zero sets $A,B$, allowing overlap. Keep every actual source of each constraint.

The subsystem is satisfiable exactly when $B$ is unreachable from $A$. Indeed all reachable variables must be one and setting just those variables to one works if they miss $B$. This holds after every variable deletion, with deleted terminals removed. Thus the minimum variable deletion cost is exactly
$$
 p=\max\{\text{number of vertex-disjoint directed paths from }A\text{ to }B\}.
$$
A doubly forced vertex supplies a path of length zero. Split each variable into input and output with unit capacity between them. Attach a source to the inputs in $A$, the outputs in $B$ to a sink, and route implications from outputs to inputs. Give all these extra arcs capacity $m+1$. Integral flow and minimum cut give the formula including deletable terminals. No width assumption occurs.

If shared contacts matter, one can first discard $Y\subseteq R$ from the **selection**, retaining the ambient graph. Drop only clause sources using $Y$. Write $p_Y$ for the surviving path packing. The mixed cost for the subsystem is precisely $\min_Y (|Y|+p_Y)$. Disjointness of paths need not imply disjointness of tips.

## 2. Price only same-value triangles

For each remaining source forbidding $(0,0)$ or $(1,1)$ record its two distinct variables and its exterior tip as a triple in $\mathcal E$. Let $\mu$ be the minimum total number of variables and selected points to discard to make the full formula satisfiable. Then
$$
 \boxed{q\le\mu\le\tau(\mathcal E)+\min_{Y\subseteq R}(|Y|+p_Y)
                   \le\tau(\mathcal E)+p.}                         \tag{1}
$$
The lower bound follows because discarding $i$ variables and $j$ points with a satisfying assignment gives $C+q-i-j$ safe points in $G$. For the upper bound take the union of a triple cover and a mixed deletion solving the implication subsystem. All same-value clauses disappear, and further restrictions preserve satisfiability. Merely solving the two subsystems separately would not suffice, since their assignments may disagree.

There is an exact joint version of this upper bound. Minimize
$$
              |K|+|Y|+p(D-Y-K)                                    \tag{2}
$$
over covers $K\cup Y$ of $\mathcal E$ with $K$ variables and $Y$ selected points. Here $D-Y-K$ deletes sources using $Y$ and variables in $K$. The result is the exact cost if every same-value source must be removed outright. This can overcharge the full problem, where such a clause can also be satisfied by the assignment.

For any assignment of each triple to either incident variable, match the resulting variable-tip pairs. Every cover of the assigned pairs covers the triples. Conversely an optimal triple cover can be respected by assigning each triple whose tip is outside the cover to a covered variable. Thus
$$
                 \tau(\mathcal E)=\min_{\text{assignments}}\nu(\text{assigned pairs}).
$$
In particular every assignment gives at least $[q-p]_+$ pairs with distinct assigned variables and tips. The other variable ends may repeat. A maximal disjoint triple packing has size at least $\lceil[q-p]_+/3\rceil$.

## 3. Exact cost by choosing which value to forbid

For each same-value clause forbidding $(a,a)$ on $i,j$, choose one of the variables and forbid value $a$ on it by a unit. Call this choice a pinning $\rho$. For duplicate sources one may pin the clause once, retaining all its sources. After discarding $Y$ from the selection, a pin is active when its clause still has a source. If the pinned variable is omitted the unit disappears. If only the **other** variable is omitted the unit remains. This deliberate strengthening is essential for the ordinary path formula.

Write $p_Y(\rho)$ for the path number in this unit-augmented implication system. Then
$$
 \boxed{\mu=\min_{Y\subseteq R,\rho}(|Y|+p_Y(\rho)).}              \tag{3}
$$
For fixed $Y$ the inner minimum is the exact variable deletion cost of the surviving full formula. A solution after pinning solves the original restrictions. Conversely take an optimal omitted set and assignment for the full formula. Pin each active same-value clause to an omitted end if possible, otherwise to an end already avoiding the forbidden value. The same assignment works at the same cost. This proves (3).

In particular **every** pinning must supply at least $q-|Y|$ disjoint paths after any temporary discard $Y$. One flow evaluates a fixed pinning. Nothing here makes optimizing all pinnings a single flow computation. The paths certify failure of their strengthened system and need not be contradictory cores of the unstrengthened formula.

For $Y=\varnothing$, take $q$ such paths. They use at most $m-q=b-1$ arcs in total. Thus for each positive integer $h$ at least $[q-\lfloor(b-1)/h\rfloor]_+$ paths have fewer than $h$ arcs. In particular at least $[m-2b+2]_+$ variables are doubly forced **after pinning**, even at arbitrary width. If no same-value clauses occur these are ordinary double blocks.

## 4. Common cover records

Fix a pinning rule on all possible same-value sources before the exterior selection is known. Use the same choice for duplicate sources of a clause. In $G-W$ list records of $q$ vertex-disjoint paths including their two forcing units per path. For every required nonpermanent arc choose an actual exterior tip. For each forcing unit choose its actual trigger, either one or two exterior points for an original unit, or the one tip of a pinned clause. Include only records whose combined trigger set is intrinsically safe in $G-W$, and retain every support obtained by adding one actual exterior witness per selected edge. The total trigger count is at most
$$
                       (b-1)+4q=m+3q.
$$
The support count need not obey this bound. In particular an unselected witness can be used many times.

A common deletion hitting all supports at cost at most $\Delta_b(C)-2n$ pays. Otherwise a large surviving $R$ supplies such paths and a surviving support, by (3). This works for **any one** fixed pinning rule. For a stronger test one can require the paths for several rules to coexist on one safe union, allowing different paths for each rule. It is invalid to combine independent certificates on incompatible selections.

A second record avoids artificial units. Assign every same-value source to an incident variable as in section 2. Take a maximum variable-tip matching of size $j$ and its minimum cover. If $j\ge q$ keep just $q$ assigned pairs. Otherwise record all $j$ matched pairs and one charged endpoint per pair from the cover. The cover consists of exactly these $j$ objects. After temporarily discarding them, (1) or (2) forces $q-j$ ordinary disjoint paths. Record the surviving sources, avoiding charged objects. This costs at most $j+m+3(q-j)=m+3q-2j$ trigger points. These two types of record handle arbitrary permanent width without deleting a single permanent interaction.

As in [the greedy support test](ForestReturns.md#3-a-joint-affordable-cover-from-local-contacts), one can repeatedly find a surviving record and delete its trigger points. This constructs a cover if completed within budget. A first failure must allow at least $1+\lfloor(\Delta_b-2n)/(m+3q)\rfloor$ successive records with disjoint trigger sets for any fixed pinning. The graph witnesses are recomputed between rounds. Small records need not extend to large selections, so failure of this sufficient deletion test is not itself a first failure.

## 5. Why the endpoint optimization remains substantive

Let $F$ be any finite nonempty triangle-free graph on $n$ indices with independence number $a$ and $e$ edges. Write $t=n-a$ for its vertex cover number. We construct an actual witness pair and a large supported exterior selection with
$$
                  m=n,\quad b=a+1,\quad q=t,\quad p=0,
                  \qquad \mu=\tau(\mathcal E)=t.
$$
Assume $e>0$ so $b\le n$.

Use the [icosahedral module](ForestReturns.md#4-a-paid-family-with-no-tight-set-and-a-branch-requiring-both-losses) at $01$, with $S_0=\{0,1,4,6,8,9,11\}$ and $T_0=\{2,4,6,7,9,11\}$. Its safe rank is six, $S_0$ survives erasing $01$, and $T_0$ is the unique intrinsic top after opening both endpoints and avoiding their tips.

* For each index append the path $7-a_i-d_i-v_i-u_i-z_i$ with only 7 shared.
* Put a copy of $F$ on the $v_i$. For each edge $ij$ give $v_iv_j$ its own new tip $r_{ij}$ adjacent to those two points.
* Let $P$ consist of the $n$ points $z_i$ and the $e$ tips. Add an independent set $H$ of $e+a$ points with all edges between $P$ and $H$. Add no other edges.

The path edges and all $P,H$ edges are bare. The only new triangles are $v_iv_jr_{ij}$ and the graph is $K_4$-free. Extend $S_0$ by $H$ and all $a_i,v_i$, and $T_0$ by $H$ and all $d_i,u_i$. These satisfy the same witness and intrinsic opening conditions. The rank is
$$
                        C=6+2n+e+a.
$$
Indeed without $P$ the old module, $H$ and the two bare pairs per index give the bound. With any of $P$, all of $H$ is excluded. For selected $v$ indices $J$, at least $|E(F[J])|$ edge tips are absent. Every chosen $u_i$ excludes its own $z_i$. Thus the contribution from $P$ and all $v_i,u_i$ is at most $n+e+|J|-|E(F[J])|\le n+e+a$, since dropping one endpoint per induced edge leaves an independent set. The other pairs contribute at most $n$. The displayed top attains the bound. An eligible intrinsic top must use $T_0$, forcing all $d_i$ and excluding all $v_i$. The case using $P$ then falls short by $a$. Thus the extended top maximizes overlap as required.

Match $a_i$ to $d_i$ and $v_i$ to $u_i$, leaving roots 2 and 7. Delete just the latter $n$ pairs as $W$. Take
$$
              R=(S_0-\{0\})\cup\{a_i:i\in V(F)\}\cup P.
$$
This is intrinsically safe outside $W$ and has size $C-a=L$. All old supports needed for its old edges remain in the module. Choose $v_i$ at one. Each $z_i$ forces one, and each $r_{ij}$ forbids two ones. There are no other nontrivial clauses. The original paths have no forced-zero target. Pinning each edge to one endpoint gives precisely the doubly forced indices chosen to cover the edges. The minimum path count is therefore $t$. The rank lower bound $q=t$ and a vertex cover of $F$ give equality also for the mixed cost and the triple cover.

For an odd cycle of length $2h+1\ge5$ this requires $h+1$ paths under every pinning, although at most $h$ disjoint original variable cores exist. In particular the pinned paths must not be interpreted as a packing of original contradictions.

**Why this cannot be a first failure.** Delete $P\cup H$. The remaining cap is at most $6+2n$, a drop of $e+a$. The cost $n+2e+a=2(e+a)+t$ is paid by the [four-point step](../111-synthesis/Bridge.md#2-global-constructions-and-reusable-outputs), since $t\le e$. This family tests the full local charge and the large-selection condition, not resistance to all deletions. The construction does not require the particular region $W$ to be affordable for every $F$.

## 6. Remaining obligation and checks

The high permanent width restriction is gone from this test. A first failure would still need to sustain the path requirement for every pinning and every affordable deletion. No argument here forces a common cheap cover or a deficient pinning in every such graph.

Run [directed_returns.py](directed_returns.py) with assertions enabled. It compares path packing with direct omission on 2,000 surviving formulas, testing 10,011 pinnings, the projected matching identity and the mixed bound. It also checks the original graph witnesses and exterior clauses for the five- and seven-cycle constructions. The general theorems are paper proofs.
