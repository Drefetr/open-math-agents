# Recursive elimination of crossing triangle witnesses

**Result.** On each marked cut a minimum-marked first failure needs a nonbipartite graph of surviving spokes. The elimination can take arbitrarily many rounds even when every initial spoke passes the static two-tip test. More strongly, every independent choice of spokes must miss a whole rectangle's triangle menu. If deleting one clash suffices, that clash must have a witness of order $C+1$ with exactly one original forbidden clique.

## 1. Restricting the contacts without changing the wiring

Use one original four-clique-free graph $G$ at cap $C$ and a cut $A,B$ crossed by a mark. Contacts are ordered crossing pairs. A clash means a shared endpoint and adjacent opposite endpoints. Legal contacts have no clashes. Installing them as the whole cut gives bare crossing edges and strict mark descent if cap is preserved.

Fix one positively weighted deficit minimum $F$ with fewest contacts, as in [contact closure](ContactClosure.md). For every pair $S=(X,Y)$ of inclusion-maximal intrinsically safe shore sets with $r_S=|X|+|Y|-C>0$ put $h_S=\min(r_S,\nu(F[X,Y]))$ and $\delta_S=r_S-h_S$. At a minimum-marked first failure choose any deficient target $R$. The tests are
$$
 Q=U\times V\subseteq X\times Y,\qquad
 j_Q=|U|+|V|-C=\delta_S+1-[S=R]>0 .
$$
Hitting every test raises $h_R$ while preserving all other lower bounds $h_S$, by the matching-cover theorem.

Give $Q$ the menu $P_Q$ of original bare crossing edges in $Q$ and both crossing spokes of every original triangle inside $U\cup V$. It is nonempty by the cap and intrinsic shore safety. Activate an empty footprint $F\cap Q$ immediately. Subsequently activate a test once every contact of its footprint clashes with some menu contact of an already active test. Use the least closure. Thus singleton private exposures activate with one threat, and multiple exposures need all their threats on this same wiring.

A legal menu transversal of the active tests would improve the objective. Retain just its used contacts, delete all threatened members of $F$, and insert the transversal. Each inactive test retains an unthreatened contact. Consequently there is an inclusion-minimal insoluble family $\mathcal H$ among the active tests. Here a hit must belong to the test's own menu. One cannot simply transfer a matching argument about arbitrary cells to this restricted domain.

For each $Q\in\mathcal H$ take a legal solution $K_Q$ of the others consisting only of contacts used in their menus. It misses $P_Q$. Every $p\in P_Q$ clashes with some $q\in K_Q$, or one could add $p$. Neither can be an original bare edge because the clash forms an original triangle. In particular $q$ is a spoke of a triangle in another member of $\mathcal H$. If $q$ were in the grid $Q$, that clash triangle would lie inside $U\cup V$, giving $q\in P_Q$. Thus $q$ is outside the grid. The same $K_Q$ competes against the entire menu. There are no original bare edges in any of these tests.

## 2. Peeling and a direct construction

Start with all crossing triangles whose internal edge has a tip in its own shore. Write $E$ for their spoke pairs, $P$ for the union of those pairs, and $J$ for the graph of **all** clashes induced on $P$. In particular $E\subseteq E(J)$, possibly strictly. Delete a pair if either endpoint has degree below two in $J$. Recompute $P,J$ and repeat to stability. Use $E_*,P_*,J_*$ for the result. Simultaneous rounds and sequential deletion agree because degrees can only fall, and no stable subfamily can lose its first pair.

Every triangle in every member of $\mathcal H$ survives. Its internal edge has a tip in its shore by intrinsic safety. Each spoke sees its partner and a distinct outside competitor from section 1, itself a spoke in the family. This proves survival by induction. In particular each surviving triangle passes the static test of [three multiply supported edges](ContactClosure.md). For this last assertion even outside $\mathcal H$, a second clash gives a second tip on a spoke. A bipartite $J_*$ is impossible since either colour class hits all the surviving pairs.

There is a direct sufficient construction even without the optimization. Seek an independent subset of $J_*$ meeting each pair of $E_*$. This is a two-literal formula with a positive clause for each surviving pair and a negative clause for each clash. To lift a solution undo deletions in reverse sequential order. For the restored pair $pq$ with $p$ of degree one when deleted, keep the solution if it contains $q$, and otherwise add $p$. Its only possible clash then is $q$. Restore all original bare crossing contacts too. Every original crossing triangle either has a chosen spoke or has an internal edge that became bare on its shore. Thus any safe output selection was safe originally. This proves descent. In particular one must distinguish a clash from a pair that actually needs coverage for this construction.

## 3. Which odd cycles can carry the obstruction?

For $Q\in\mathcal H$ let $T_Q$ be its nonempty set of actual triangle pairs. All lie in $E_*$. For **every** independent $I$ in $J_*$ some $Q\in\mathcal H$ satisfies
$$
                    T_Q\subseteq E_*[P_*\setminus I].
$$
Otherwise $I$ hits the family. Here the right side means pairs with both endpoints outside $I$. In addition
$$
 j_Q\le \tau_{\rm triangles}(U\cup V)\le |T_Q|.
$$
Indeed removing a transversal of those triangles leaves an originally safe set. Both inequalities use the absence of bare edges in this rectangle.

Let $D$ be any set of clashes with $J_*-D$ bipartite. If the deleted clashes are all monochromatic in one colour **and none in the other**, the latter colour is independent in $J_*$. Thus $D$ must contain an entire $T_Q$, of size at least $j_Q$. For general $D$ there can be violations in both colours. Choose either colour and remove a vertex cover of its internal clashes to obtain $I$ above. A missed pair is then either a clash in the opposite colour or incident to a removed spoke. A stronger bound uses original vertices. Let $Z$ be any set of spokes with $J_*-Z$ bipartite. Either colour class of this residual graph is independent in $J_*$. For each choice a missed test has every triangle incident to a spoke of $Z$, since every surviving pair disjoint from $Z$ has both colours. Hence
$$
                         j_Q\le \nu_{A,B}(Z)\le |Z|.
$$
Here we take a minimum vertex cover of $Z$ viewed as crossing contacts on the original shores, using bipartite matching duality. It hits every triangle of the missed test. The tests for opposite colours can differ. Taking one endpoint of each clash in $D$ as a deleted spoke gives $|Z|\le |D|$. Even an arbitrarily large $Z$ concentrated at one original vertex forces $j_Q=1$, though it need not force uniqueness of the triangle.

In particular if $J_*-e$ is bipartite for a single clash $e$, its endpoints must have the same colour. The other colour gives $T_Q=\{e\}$ and $j_Q=1$. Thus $e$ must be a surviving triangle pair, and $U\cup V$ has order $C+1$ with that triangle its unique forbidden clique. This holds simultaneously for **each** such $e$ using the same $\mathcal H$. If the sole nonbipartite component is an odd cycle, every cycle clash has a distinct such test, regardless of cycle length. This consequence uses the actual menus rather than an assumption that all triangles are sharp.

## 4. Two strict separations

Use a hub $x$ as one shore. On the other shore take a triangle-free graph $B_0$, join $x$ to all its vertices, and for each designated edge of $B_0$ add a separate vertex adjacent just to its ends. The new vertices are not adjacent to $x$. The graph is four-clique-free. Initial pairs correspond exactly to designated edges, while clashes on their endpoints come from all of $B_0$.

* Start from any odd cycle of length at least five. At each rim vertex attach a path with positions $0,1,\ldots,2t$, position zero the rim vertex, $t\ge1$. Designate the disjoint pairs $(0,1),(2,3),\ldots,(2t-2,2t-1)$ on each path. All endpoints have degree at least two in $B_0$, so all designated triangles pass the static test and their spokes induce the odd rim among other clashes. Position $2t$ contributes no spoke to the initial pairs. Each simultaneous round strips the outermost remaining pair on each path. The core is empty after exactly $t$ rounds. Reverse insertion repairs this marked cut.
* Take the odd cycle alone and designate all edges except one. Every spoke survives and the clash graph is the odd cycle. Alternating on the designated path with both ends omitted is legal and covers every required pair. The missing edge has no internal tip in its shore. This realizes the single-clash escape of section 3.

These controls concern the cut tests, with no first-failure order claim. The [earlier odd-cycle family](ContactClosure.md#4-why-the-obstruction-alone-does-not-certify-failure) still shows why a failure on original contacts cannot by itself exclude new contacts. No argument here forces a favourable cut at Ramsey order. See [checks](spoke_peeling.py).
