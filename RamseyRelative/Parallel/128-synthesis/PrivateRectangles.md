# Private rectangles and the cost of blocking a cut

**Result.** A contact-minimal optimum has a private rectangle for every contact. For contacts critical in the same demand there is a joint price. Either several can be exposed in a single larger rectangle, or extra contacts inside the demand consume part of its Ramsey allowance. This gives a bound on how many blockers one demand can supply. The original cap charges an extra independent set of endpoints whose sole blocker is an old contact. A control at order $M(C)+1$ shows why the prices alone, without the original cap constraint, cannot force success.

Use the [batch-switch setting](BatchSwitches.md). On one cut $A,B$ crossed by a mark, recompute intrinsic safety on each induced shore. Demands $S=(X,Y)$ pair inclusion-maximal safe sets with $r_S=|X|+|Y|-C>0$. Both shore ranks are at most $C$. A legal contact set $F$ has independent rows and columns. Write
$$
 h_S=\min(r_S,\nu(F[X,Y])),\qquad \delta_S=r_S-h_S .
$$
Minimize $\Phi=\sum_S\lambda_S\delta_S$ for fixed strictly positive weights, then minimize $m=|F|$ among the minimizers. Keep this **one** $F$ throughout. At a minimum-marked first failure $\Phi>0$ since zero would give a same-order repair with fewer marks. Sections 1 and 2 use no order hypothesis.

## 1. Private contacts and extensions

Call $e$ critical for $S$ if deleting it lowers $h_S$. Every contact is critical somewhere. Otherwise deleting it preserves legality and the minimum objective with fewer contacts. For a critical contact,
$$
 \nu(F[X,Y])=h_S,\qquad \nu((F-e)[X,Y])=h_S-1.
$$
In particular **every** maximum matching there uses $e$. Cover the latter graph by $h_S-1$ vertices using bipartite matching duality. Neither endpoint of $e$ is covered, or the original matching number would be smaller. The remaining $U\subseteq X,V\subseteq Y$ satisfy
$$
                    F[U,V]=\{e\},\qquad |U|+|V|=C+\delta_S+1.        \tag{1}
$$

There is a propagation rule. Every maximal extension pair $S'$ of $U,V$ is a demand with $\delta_{S'}\ge\delta_S$. The rank on $U,V$ is $C+\delta_S$ and rises by one without $e$. Hence equality of deficits forces $e$ critical for $S'$ too. At maximum deficit this holds for the full product of extensions. In particular two such private witnesses at maximum deficit for contacts sharing an endpoint cannot have a common extension pair. Their unions on at least one shore contain a forbidden set of that shore.

## 2. Joint exposure or extra contacts

Fix $S=(X,Y)$ with $c_S>0$ critical contacts, and choose a maximum matching $M$ there, of size $h=h_S$. Index its edges $x_i y_i$. Draw an arc $i\to j$ for $i\ne j$ if $x_i y_j$ is installed. A critical index lies on no directed cycle, as flipping the cycle would avoid its edge. Reachability thus partially orders the critical indices.

For any subset $K$ of critical edges, deleting $K$ drops the matching number by exactly $|K|$ **if and only if** its indices are pairwise incomparable.

* If two are comparable, take a shortest directed path between distinct indices of $K$, with no internal index in $K$. It gives an augmenting path from the newly free left endpoint to the newly free right endpoint for $M-K$ in the remaining graph.
* Conversely an augmenting path for $M-K$ cannot join two originally free vertices, by maximal size of $M$. If just one end is newly free, it would augment after deleting only the corresponding critical edge, impossible. If both are newly free the path gives reachability between their indices, or a cycle through one critical index. Here an unmatched vertex cannot be internal to an augmenting path.

Let $w$ be the maximum number of incomparable critical indices and use such a $K$. Removing a cover of size $h-w$ after deleting $K$ exposes a rectangle
$$
 F[U,V]=K,\qquad u+v=C+\delta_S+w,\qquad u=|U|,\ v=|V|.              \tag{2}
$$
All $K$ endpoints survive, since otherwise the remaining contacts of $K$ could not restore $w$ units of matching. Conversely any such exposure for a subset of critical edges gives the full matching drop by covering the complement within $X,Y$.

There are also at least $c_S-w$ contacts of $F[X,Y]$ outside $M$. Indeed at most $w$ critical indices are maximal in the order. From each nonmaximal one take the first arc towards another critical index. Their tails are distinct. For example a triangular matrix with diagonal and superdiagonal contacts has all diagonal contacts critical but $w=1$. Counting them as jointly exposed would be wrong.

## 3. Ramsey price for the entire critical class

Now impose $|A|+|B|=M(C)+1$, $M(t)=R(3,t+1)-1$, and smaller-cap comparison. Write
$$
 D_S=\sum_{S':\,X'=X}\delta_{S'}+\sum_{S':\,Y'=Y}\delta_{S'} .
$$
This counts $\delta_S$ twice. For the very same $U,V$ in (2), the [row and column charge](BatchSwitches.md#charging-only-deficits-in-the-same-row-and-column) gives
$$
 |N_F(U)|+|N_F(V)|+D_S\ge M(C)+1-M(C-u)-M(C-v).                     \tag{3}
$$
For clarity, in each maximal $Y'$ at most $C-u+\delta_{(X,Y')}$ points avoid $N_F(U)$, by counting matching edges starting in $U$. Nonpositive demands need no allowance. Delete the neighbours and at most the indicated excess per $Y'$. The remaining rank is at most $C-u$ by extending safe sets in the original shore. Apply smaller-cap comparison and reverse the roles for the other inequality. No emptiness assumption on $F[U,V]$ is needed.

Inside $X,Y$ the two neighbourhoods contribute at most
$$
 (|Y|-v+w)+(|X|-u+w)=h+w.
$$
Outside that rectangle each further contact contributes at most one. Section 2 shows that at most $m-h-(c_S-w)$ contacts are outside. Combining gives
$$
 \boxed{m-c_S+D_S\ \ge\ M(C)+1-M(C-u)-M(C-v)-2w.}                  \tag{4}
$$
The subtraction of **all** $c_S$ is the point. A long chain cannot evade the price simply because only one of its critical contacts can be exposed at a time.

For a width-free test define
$$
 Q_S(j)=\min_{\substack{u+v=C+j\\1\le u\le |X|,\ 1\le v\le |Y|}}
        \big(M(C)+1-M(C-u)-M(C-v)\big)\qquad(1\le j\le r_S).
$$
Then $Q_S(j+1)\ge Q_S(j)+2$ by decreasing one positive coordinate above one in a minimizing pair and adjoining a disjoint edge in the Ramsey comparison. Since $\delta_S+w\le r_S$, (4) gives
$$
          c_S\le m+D_S+2-Q_S(\delta_S+1).                           \tag{5}
$$
Superadditivity also gives $Q_S(j)\ge\Delta_j(C)+1$. The sharper bound (4) keeps the actual two sizes.

## 4. Paying for the blockers of one empty rectangle

Assign each contact to **one** demand where it is critical. Let $p_S$ count the assignments. They form a matching within each demand, and
$$
 \sum_S p_S=m,\qquad
 0\le p_S\le b_S:=\min\{h_S,[m+D_S+2-Q_S(\delta_S+1)]_+\}.           \tag{6}
$$
Set $b_S=0$ when $h_S=0$ without evaluating $Q_S$. A contact critical in several demands receives just one assignment. Also $m\le\sum_S h_S$, since every choice of full certificates contains every installed contact somewhere.

Take any deficient demand $R$ and its [blocked rectangle](BatchSwitches.md#2-freeze-the-other-certificates) $U_0,V_0$, of combined size $C+\delta_R$. Every cell clashes with a contact of $F$, and none is installed there. A row blocker joins $U_0$ to $B-V_0$, a column blocker joins $A-U_0$ to $V_0$. If some row has no row blocker, every column must have a column blocker. Consequently at least one of
$$
 \begin{aligned}
 |U_0|&\le\sum_{S=(X,Y)}\min\{p_S,|X\cap U_0|,|Y-V_0|\},\\
 |V_0|&\le\sum_{S=(X,Y)}\min\{p_S,|Y\cap V_0|,|X-U_0|\}
 \end{aligned}                                                       \tag{7}
$$
holds. The same assignment must work for **all** holes. Include $R$ in these sums since a blocker certified elsewhere may also be critical for $R$.

One can retain full cell coverage by using the [blocking weights](BatchSwitches.md#3-a-sufficient-cut-test-without-a-starting-wiring) on $U_0,V_0$. Sum over demands the maximum weight of a matching of at most $b_S$ cells in its rectangle outside the hole. The result must be at least $|U_0||V_0|$, since the actual assigned contacts are such matchings. Independent maxima give only an upper bound. Thus if no common counts and holes pass these tests for a cut, the optimum on it is zero and the cut repairs.

### A further charge from the original cap

Now use the actual original crossing pattern of $G$. Put $j=|U_0|+|V_0|-C>0$. Among the installed contacts blocking cells of this hole, let $Z\subseteq U_0\cup V_0$ consist of their endpoints **inside** the hole. Each blocker has exactly one such endpoint. Let $L\subseteq Z$ consist of vertices incident to exactly one blocker where that blocker is an original edge of $G$. Then
$$
                        |Z|\ge j+\alpha(G[L]).                       \tag{8}
$$
In particular equality $|Z|=j$ would require every such endpoint to have multiple blockers or a genuinely new contact.

To prove this, take any independent $I\subseteq L$ in the original graph. Deleting $Z-I$ from the hole leaves an original safe selection. The two projections were already safe in $G$. A remaining original bare crossing would have to be blocked at an endpoint in $I$. The old blocker and the internal adjacency causing the clash would put that bare edge in a triangle. A remaining crossing triangle has two crossing edges. Both must be blocked, and at most one of the triangle's vertices belongs to $I$. Thus the common endpoint of its two crossing edges would have to block both with its sole old contact. That contact's other endpoint lies outside the hole and sees both opposite vertices. This gives a four-clique in $G$, impossible. Now apply the original cap.

The same argument works if only a subfamily of contacts covering every cell is used to define $Z,L$. For an explicit joint test, categories in (7) now have to fund **both** orientations together.
$$
 j+\alpha(G[L])\le |Z|\le
 \sum_{S=(X,Y)}\min\left\{p_S,\
 \min(|X\cap U_0|,|Y-V_0|)+\min(|Y\cap V_0|,|X-U_0|)\right\}.        \tag{9}
$$
Each assigned contact can count in at most one category. Equation (9) holds for every hole and every such subfamily with one common assignment. It charges distinct inside endpoints, whereas (3) charges distinct exterior neighbours. If one does not know $\alpha(G[L])$, each of the two shores of $L$ is triangle-free, so a shore of size above $M(t)$ suffices to charge at least $t+1$.

### Regression filter using original forbidden cliques

Fix the original graph, the cut and **one** legal wiring $F$ for all holes. For each blocked hole write $W=U_0\cup V_0$, choose $Z$ as above and set $s=|Z|-j$. Use the original bare edges and triangles contained in $W$, with bare status computed in all of $G$. Both shore selections are intrinsically safe, so every such conflict crosses. Every crossing cell in the hole is blocked at one of its endpoints. Thus each conflict $f$ has a nonempty projection $f\cap Z$.

Keep all sources for each projected set in the hypergraph $\mathcal P$ on $Z$. Let $H$ be the points occurring as singleton projections. For $I\subseteq Z$ the following conditions are equivalent.

* $I$ contains no member of $\mathcal P$.
* $(W-Z)\cup I$ is safe in the original graph.

Indeed $f$ is contained in this union exactly when $f\cap Z\subseteq I$. Since $|W-Z|=C-s$, the original cap requires $\alpha(\mathcal P)\le s$. This is exact for selections containing all of $W-Z$. It does not certify the cap on arbitrary selections. A negative slack already gives an excess in $W-Z$. Otherwise a violation gives $s+1$ points in $Z-H$ extending $W-Z$ to an actual safe $(C+1)$-set.

* At $s=0$ one needs $H=Z$. Every endpoint needs a specific original conflict meeting $Z$ there alone, even for new or multiple blockers.
* At $s=1$ every pair of $Z-H$ must itself be a projection. Adjacency alone is insufficient. Each projected pair is an original edge, so $Z-H$ is a clique of size at most three.
* For general nonnegative $s$, an independent set in $G[Z-H]$ avoids all projections. Each shore of $Z-H$ is triangle-free, so each has at most $M(s)$ points. The earlier set $L$ is contained in $Z-H$ by the singleton old-blocker argument, recovering (8).

Using all active blockers for a hole suffices for this filter. A covering subfamily can only shrink $Z$, so any violating selection containing its larger fixed complement also contains the original fixed complement. Keep the same original witnesses and wiring when moving to another hole. Rejection identifies a failed original-cap assumption for the supplied data, not a repair of that wiring.

The [projection checker](hole_projections.py) accepts a list of holes on one wiring, records their source cliques and returns a violating selection when present. Its controls include two different holes on one wiring, loss of bare status through an outside tip, a triangle witnessing a multiple-blocker endpoint, and adjacent vertices with and without a projected pair. These are conditional tests, including deliberate cap failures. The [private-rectangle regression](private_rectangles.py) also compares the equivalence above for every endpoint subset on the existing 261 positive holes, with 12 at slack zero, 201 at one and 48 at two.

## 5. Can the prices coexist at Ramsey order?

Yes if one retains the order and shore ranks but drops the **original global cap**. For every $C\ge13$ take $A$ a triangle-free extremizer of order $M(C-1)$ and independence number $C-1$. Take $B$ a maximum matching plus a possible isolate on $\Delta_1(C)+1$ vertices. Both shore ranks are below $C$ by the [inherited jump bounds](CrossingErasures.md#6-rigidity-at-partition-gap-one), $4\le\Delta_1(C)\le C+1$. Connect one endpoint of a matched edge of $B$ to both ends of one edge of $A$. This is a marked cut in a $K_4$-free graph of exactly the target order.

Every legal bare rewiring is triangle-free on $M(C)+1$ points, hence fails at cap $C$. For any positive weights a sparsest optimum therefore has a blocked rectangle. It has a contact too, since from the empty wiring any one cell of a demand improves the objective. The private and order inequalities (1)-(7) apply simultaneously under the same smaller-cap input. But the original graph admits an independent set combining a maximum of $A$ with a maximum of $B$ avoiding the connector. Its size exceeds $C$. Thus this is **not** a first failure. The control shows that the two shores, a marked crossing and the order alone cannot exclude the obstruction.

The control does not justify dropping the original cap in (8). What remains open is whether a first failure can sustain the combined prices on every marked cut, in particular when new or multiple blockers make $L$ small. The [checks](private_rectangles.py) compare 1,704 joint exposures with direct matching loss on three-by-three graphs. They also test 261 positive holes on five vertices, including 186 with old singleton blockers. These local checks do not establish first-failure order. The general results are paper proofs.
