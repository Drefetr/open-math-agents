# When a tight list witness reaches an original maximum

A private witness in [LiveForcing](LiveForcing.md) can be chosen so that **every other blocked root has two disjoint blockers**, with a simultaneous strict Hall condition. This gives an exact alternative. Either the witness already supplies an original maximum, or every lift to a maximum inside the same pool must bring in a prescribed set of roots together. A failed lift buys extra matching edges across the full and thinned lists. The failure can consume the whole deficit, even for an inclusion-minimal first round.

## 1. Minimize the exterior witness

Use independent roots $I$ in one four-clique-free graph $G$ of safe rank $C$, with safety excluding bare edges and triangles. Use any one round of LiveForcing. Its exterior family is hereditary, with every member originally safe. At root $j$ the full blockers in a member $S$ are the original bare neighbours in $S$ as singletons and the edges of $G[S]$ tipped by $j$. The current lists keep the singletons and some pairs. Write $A(S)$ for roots with no full blocker and $R(S)$ for those with no retained blocker. Thus
$$
                    A(S)\subseteq R(S),\qquad |S|+|R(S)|\le C.
$$
For a necessary new entry $xy$ of root $i$, take an **inclusion-minimal** witness $S$ with equality and with $xy$ the sole retained blocker of $i$ there. Such a witness exists by deleting the entry from the lists and testing the violated inequality. Keep the lists fixed. Set
$$
 A=A(S),\quad J=(R(S)-A)\cup\{i\},\quad B=I-(R(S)\cup\{i\}),
 \qquad q=|J|-1.
$$
Thus $S\cup A$ is genuinely safe of size $C-q$ and $|S|+|I|=C+|B|+1$.

For nonempty $Z\subseteq S$, let $b(Z)$ count members of $B$ released by deleting $Z$ under the **retained** lists. Then
$$
                         b(Z)\le |Z|-1.                         \tag{1}
$$
If $Z$ hits $xy$, root $i$ also becomes available, proving (1) by the list inequality. Otherwise equality $b(Z)=|Z|$ would give a smaller private witness for the same entry. This use of minimality is valid even at a positive round, since $S-Z$ remains in its current exterior family.

Project each retained blocker of each root in $B$ to any one of its points in $S$. Every nonempty $U\subseteq B$ has at least $|U|+1$ projected neighbours, since those neighbours release $U$. In particular one may forbid any single point and still match all of $B$. Each root there has two disjoint retained blockers. Otherwise the family is pairwise intersecting, hence a star or the three edges of a triangle, and a triangle in the link would make a four-clique. A star contradicts (1).

## 2. Simultaneous lifting and the exact shortfall

Work inside $S\cup I$ with witnesses frozen in $G$. If $q=0$ we already have the maximum $S\cup A$. Suppose $q>0$. Any original maximum in this region must omit some nonempty $Z$ of $S$, since all roots outside $A$ are blocked on $S$. By (1), **every** originally safe $T$ in the region with $Z=S-T\ne\varnothing$ satisfies
$$
              C-|T|\ \ge\ |(A\cup J)-T|+|Z|-1-b(Z).             \tag{2}
$$
Indeed $T$ can use at most $b(Z)$ roots of $B$. Consequently every maximum must contain all of $A\cup J$, including the pivot $i$. It cannot retain both $x,y$. More precisely a maximum exists if and only if some nonempty $Z$ hits every full blocker of $J$ and releases $|Z|-1$ members of $B$ under their full lists. Necessity follows from (2), and sufficiency by simultaneous return. This answers the stronger question of lifting **while keeping the private pair** exactly: it is possible if and only if $q=0$.

For any such lift let $U$ be its returned roots of $B$. For each of their retained blockers choose an arbitrary point in its intersection with $Z$. In the resulting lists one can choose two points per root to give a **spanning tree on $Z$**, one edge per root. These are choices of blocker points, not claimed edges of $G$. Indeed strict Hall holds by (1) and $|U|=|Z|-1$. For completeness, if a nonempty proper subfamily attains the strict bound, solve it recursively, contract its union to a single vertex, and solve the remaining family. Strict Hall after contraction follows by adjoining the contracted subfamily whenever its union is touched. Otherwise choose any two points for one root and contract them. Every remaining nonempty subfamily had a spare point beyond strict Hall, so induction works again. The cases of zero or one root are immediate.

Write $g=C-s_G(S\cup I)$, using ambient safe rank. Project **all full blockers** arbitrarily to one point each and let $H$ be their bipartite incidence graph from roots to chosen points. Then
$$
             \boxed{\quad \min_H \nu(H)=|B|+1+g,\qquad 0\le g\le q.\quad}       \tag{3}
$$
Every vertex cover of $H$ hits every original conflict in the region, because each contains a projected edge. Conversely from a minimum transversal of the conflicts, project each blocker to a point of the transversal if its root is outside the transversal. This makes the transversal a vertex cover. Apply bipartite matching duality and the order identity in §1. The bound on $g$ follows from $S\cup A$.

For **every** projection and any specified $j\in J$ a maximum matching can cover $B$ and $j$, thus also at least $g$ further roots of $J$. Start with one projected contact at $j$. Match $B$ off its endpoint by (1), using only retained blockers there. Augment to maximum size, preserving saturation of those roots, though their matched contacts may change. Roots of $A$ have no edges. This couples the extra matches directly to the initial matching. The minimum in (3) need not be realized by independently convenient projections.

These conclusions apply to witnesses minimal for the current lists. One way to guarantee $q=0$ at initialization is to thin one prescribed root first with every other list full. Its private witnesses at that moment have $R(S)=A(S)$. They remain private and tight under subsequent feasible thinning at other roots, since no further root can be released on a tight selection. The old witness may cease to be inclusion-minimal, and this does not give simultaneous priority to every root.

## 3. All gaps occur

Take any forest $F$ on $r\ge2$ indices with $f$ edges. At each index put a triangle $x_jy_jt_j$, a private leaf $l_j$ at $t_j$ and a root $p_j$ seeing exactly $x_j,y_j$. For each forest edge $jk$ add a root seeing exactly $x_j,x_k$. Add $r-1-f$ independent vertices each seeing all leaves. No other edges are present. The pool consists of the $r+f$ roots. This graph is four-clique-free. All forest-root contacts and all leaf contacts are bare.

The original rank is $4r-1$. Each block with $p_j$ contributes at most three, since at most one of $t_j,l_j$ and at most two of $p_j,x_j,y_j$ can be used. All forest roots, all additional vertices and all triples $p_j,y_j,t_j$ attain the bound together.

In the induced exterior take just one listed pair, $x_1y_1$ at $p_1$, beyond the mandatory bare contacts. This suffices at initialization. With an additional vertex selected, all leaves are absent, so the exterior has size at most $2r+(r-1-f)$ and all $r+f$ roots fit the budget. Otherwise let $D$ index missing $x_j$. If $D$ is nonempty the exterior contributes at most $3r-|D|$ and at most $|D|-1$ forest roots answer. If $D$ is empty, reaching $3r$ requires all $y_j$, blocking $p_1$, and no forest root answers.

The set $S$ of all $x_j,y_j,l_j$ is a private witness, proving minimality of the list. It is inclusion-minimal for this entry since any nonempty deletion releases strictly fewer forest roots than points removed. Here $A$ is empty, $J$ consists of all $p_j$, and $B$ consists of the forest roots. Inside $S\cup I$ the same block bound gives rank $3r+f$, attained by taking all $p_j,y_j,l_j$ and the forest roots. Hence
$$
                       q=r-1,\qquad g=r-1-f.
$$
At $f=r-1$ the exchange tree can be the prescribed tree itself. At $f=0$ there is no improvement over the original $S$ within this region. The controls are below extremal order. They rule out a uniform lifting argument based only on minimal lists and the original cap. The missing step is to exploit first-failure order to choose the opening or pay for the simultaneous obstruction.

## 4. Even the forced component can have only maximum-gap witnesses

Here the choice of a thinning order cannot help. Fix any connected triangle-free nonbipartite graph $L$. Make $r\ge2$ disjoint copies with the following additions in each.

* A root sees all of $L$. Give each link edge a private exterior tip seeing both ends and give this tip a private leaf.
* Join the ends of each link nonedge by a private length-three path, without adding the nonedge itself.

Take the $r$ roots as the pool. Finally add $r-1$ independent bonus points, each seeing every private leaf across all copies. The paths and leaf contacts are bare. Triangles are confined to one link edge and its root or tip, so there is no four-clique. All link edges keep exterior support at initialization.

Write $h$ for the number of private paths plus the number of private tips per block, and $a=h+2$. As in [LiveForcing §4](LiveForcing.md#4-credit-the-root-that-restored-the-support), for fixed selected link points $X$ the exterior contribution of one block is at most
$$
                       h+|X|-\#\{\text{nonedges in }X\}\le a.
$$
This uses at most one internal point per private path, with none when both ends are selected, and at most one point per tip-leaf pair. Deleting one endpoint per nonedge leaves a clique. If $X$ has no edge the bound improves to $a-1$. Selecting the root therefore still gives at most $a$ in the whole block. When a bonus point is taken, all leaves are excluded and an edge in $X$ additionally excludes its own tip, so the exterior contributes at most $a-1$ per block. One link point, all tips, optimal path choices and the root attain $a$ simultaneously with the bonus points. Consequently
$$
                         C=ra+r-1.
$$

At initialization (1) of LiveForcing holds **exactly when some root lists every link edge**. Indeed if every list misses an edge, take just that edge's two ends in each link, all leaves and optimal path choices. This exterior has size $ra$ with all $r$ answers. Conversely with a full list, exterior size $ra$ without bonuses requires a link edge in every copy and blocks the full root. Every smaller exterior, including every selection with a bonus, has room for all roots.

Every minimal extension thus lists one whole link and nothing else. The listed connected nonbipartite component is forced. For every private witness of every entry there are $r-1$ answers, so its size is $ra$. It contains no bonus point, and every block contributes an edge. Hence $A=\varnothing$, and even the full region of all blocks without bonuses has rank only $ra$. **Every such witness has $g=q=r-1$**, regardless of priority. This applies before any minimization of its exterior.

All original maxima require all bonus points. This is impossible at maximum order: adjoining one new vertex adjacent only to one compulsory point preserves the cap, since a selection containing the new point must omit the compulsory one. Thus the example identifies a limitation of list forcing, with an explicit reason it cannot itself be extremal.

[Finite checks](witness_lifts.py) test the lifting formula, projections, forest examples and the block calculation.
