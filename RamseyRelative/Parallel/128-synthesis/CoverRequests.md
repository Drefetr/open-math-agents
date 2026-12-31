# Recovering sites from every vertex cover

**Result.** Keep an independent set of old labels in place. Add a triangle-free graph $F$ of bare edges on the labels. A new site can request any compatible subset of labels, **including labels with common neighbours**. A simultaneous decoder exists exactly when the requests match into every vertex cover of $F$. For a common request on all labels this pays for $\tau(F)$ additional sites. Different requests can overlap, and even the union of their rows need not be safe.

This combines the [common request](CommonRequests.md) with [smaller-cap recovery](SafeNeighbourhood.md). In a family with $p$ labels the disjoint-row partition bound gains at most $p/2$, even after optimizing extra deletions. Here the gain is $p-o(p)$. Section 4 gives a sharp example of why one matching into one minimum cover does not suffice.

## 1. Installing the graph

Use a four-clique-free graph $H$. Safety forbids its triangles and bare edges, evaluated in $H$. Choose an independent set $I$ of $p$ labels and a preliminary deletion $X$ outside it. Put $J_i=N_H(i)-X$ and $J(B)=\bigcup_{i\in B}J_i$. Choose a triangle-free graph $F$ on $I$ requiring $J_i\cap J_j=\varnothing$ only for $ij\in E(F)$.

Starting with $H-X$, install the edges of $F$. Add a family of sites $s$ with requests $B_s\subseteq I$. Give site $s$ row $J(B_s)$ and require

* the row is safe in $H$,
* every original bare neighbour of any requested label in the row is isolated there.

The second condition concerns the bare neighbours **of labels in $B_s$**. Ordinarily the sites are mutually nonadjacent. More generally use a triangle-free graph $Q$ on them with disjoint rows across every edge. No site is adjacent to a label.

All edges of $F$ and $Q$ are bare. A triangle through a site uses two vertices of its row, hence no four-clique can appear. Every old bare edge stays bare if it survives. In particular this proof allows new tips on previously marked edges stripped by $X$.

Let a safe selection in the output consist of old points $T$ and an independent site set $S$. Then $T$ is safe in $H$, and $I-T$ is a vertex cover of $F$. Every label in
$$
                      B(S)=\bigcup_{s\in S}B_s
$$
can join $T$ in $H$. Indeed a selected site forbids every original bare neighbour of each of its requests by a bare contact. Every selected link edge at that label would give a triangle with the site. Independence of $I$ allows all the returns simultaneously.

## 2. Exact capacity of the decoder

The decoder keeps all old selections and replaces each selected site by a distinct missing label it requested. The following are equivalent, writing $\tau$ for vertex cover number.

1. The decoder works on every safe selection of the output.
2. For every vertex cover $Z$ of $F$ and every independent site set $S$ there is a matching of $S$ into $Z$ along the requests.
3. Every independent site set $S$ satisfies $|S|\le\tau(F[B(S)])$.
4. For every $U\subseteq I$,
$$
                 \alpha(Q[\{s:B_s\subseteq U\}])\le\tau(F[U]).       \tag{1}
$$

For necessity in 2, take exactly $I-Z$ and $S$. This is a real safe selection since the old labels were independent and no site contacts them. Sufficiency follows from section 1. Hall's theorem gives 3 because the least possible $|B(S)\cap Z|$ equals $\tau(F[B(S)])$, extending an internal cover by every outside label. Subsets of $S$ are also independent. Taking $U=B(S)$ and using monotonicity of cover number proves the last equivalence.

Thus for mutually nonadjacent sites one may optimize integer multiplicities $m_B$ of all legal requests on this same exterior using
$$
       \max\sum_B m_B,\qquad
       \sum_{B\subseteq U}m_B\le\tau(F[U])\quad(U\subseteq I).         \tag{2}
$$
This exactness concerns the stated decoder. When $I$ itself is legal the optimum is $\tau(F)$ by taking that many copies of $I$. Without full legality a request on each edge of a matching works whenever those pairs are legal. In fact if only pair requests are used and $Q$ is empty, they must form a matching. Repetition or two incident edges would require a cover number of two on at most three vertices, impossible in a triangle-free graph with that incidence.

### Adjacent labels in different requests

One need not find a globally independent pool. Allow $H[I]$ to have edges. Require $B(S)$ independent in $H$ for each independent site set $S$. This is a pairwise check on requests. Add only nonedges of $H$ as $F$ and require that no triangle of $(H-X)+F$ contains an added edge. Keep the same row tests and disjointness across site edges, and require that no row contain both ends of an added edge. The latter condition is automatic for a full row of one label, but a union can introduce a conflict. Rows can now include other labels.

The same equivalences hold. All added label edges remain bare, no new triangle through a site uses an added label edge, and the selected requests still return together. In the necessity argument for 2 use just $B(S)-Z$ together with $S$. There are no contacts between these two sets by independence of $B(S)$, and the available requested labels are exactly $B(S)\cap Z$. Thus this tests the same matching.

For example split the edges of a triangle-free graph $L$ between two graphs on the same vertex set. Take $H$ to be their disjoint union, pair corresponding vertices by $F$, make one site per pair requesting it and take $Q=L$. Adjacent sites see disjoint rows by triangle-freeness. No row contains a whole pair because each original edge occurs in only one copy. The edge partition matters. Using two full copies would put both ends of each matching edge in every neighbouring site row, making it marked. More generally one may match distinct nonadjacent pairs, put an edge between sites whenever their pairs have an old crossing edge, and apply the proof whenever the row and triangle tests pass. In this case the matching into every cover is immediate.

## 3. Ramsey order and the price of actual overlaps

In [one first failure](StructuralGuide.md), take any graph $H$ as above of rank at most $k<C$ and write $\ell=M(k)-|H|$ with $M(k)=R(3,k+1)-1$. The decoder gives
$$
                        |V(Q)|-|X|\le\ell.                           \tag{3}
$$
This applies directly to any smaller-cap remainder. There is also a version starting in the original $G$. Take independent $A\cup I$, $|A|=a>0$, and delete $A$ and an additional $X$ outside $A\cup I$. Require $X$ to contain all bare neighbours of $A$ and hit all link edges of $A$. Use the tests in section 1 with statuses frozen in $G$. The decoder puts the requested labels back and $A$ can then return. Consequently
$$
                 |X|\ge\Delta_a(C)+1-a+|V(Q)|,                      \tag{4}
$$
where $\Delta_a(C)=M(C)-M(C-a)$. The return and all site requests may benefit from the same deletion.

For a common request on an independent pool in (3), fix $F$ before deleting anything. At each exterior point $x$ let $I_x=N_H(x)\cap I$. The compulsory deletions for bareness of the added label edges are exactly
$$
                      D_F=\{x:E(F[I_x])\ne\varnothing\}.
$$
On $J= N_H(I)-D_F$ list the bare edges, the edges with an endpoint bare-adjacent to any label, and the triangles, all in $H$. Write $c_F$ for their minimum simultaneous transversal size. The exact cost of the two row tests together with bareness of $F$ is $|D_F|+c_F$. Thus
$$
            \boxed{\displaystyle
             \max_{F\text{ triangle-free on }I}
                  \big(p-\alpha(F)-|D_F|-c_F\big)\le\ell.}           \tag{5}
$$
Only points witnessing edges actually chosen are compulsory. If the union already passes the two row tests, an arbitrary triangle-free template on $p$ vertices of independence number $r$ can be permuted at random. Writing $e$ for its edge count and $p\ge2$ gives
$$
       \sum_{x\notin I}\min\left(1,\frac{e\binom{|I_x|}2}{\binom p2}\right)
                   \ge p-r-\ell.                                    \tag{6}
$$
Indeed the summands bound the probability of each compulsory deletion. For a Ramsey template take $r$ least with $M(r)\ge p$ and restrict an extremizer to $p$ vertices. A matching template has no positive right hand side at $\ell\ge p/2$, whereas the Ramsey template still tests slacks up to $p-r-1$.

There is a useful deterministic alternative when the row tests hold. Form the graph $D$ of pairs with disjoint rows. If $D$ is triangle-free then $\alpha(D)\ge p-\ell$ by choosing $F=D$. In particular some $p-\ell$ labels have pairwise intersecting rows when $\ell<p$. A matching alone gives only $p-2\ell$ by removing its endpoints.

## 4. Two controls

**Simultaneous covers.** Use the path $1,2,3,4$ as $F$. Give two independent sites requests $\{1,2\}$ and $\{2,3\}$. They match into the minimum cover $\{1,3\}$ but cannot both use the cover $\{2,4\}$. The latter failure is realised by selecting the two sites with labels $1,3$. Even testing every minimum cover can fail in general. On a star with at least two leaves, one request for the centre alone matches into the unique minimum cover but misses the cover of all leaves. Edgeless input on the labels suffices for both examples.

**Large overlap with a large gain.** Take any triangle-free graph $D$ on $p$ labels. Make the labels independent in $H$. For each nonedge $ij$ of $D$ add $M(p)+1$ pairwise disjoint base edges, each with both $i,j$ as tips. At each label add a private pentagon with that label and one private point as two independent universal tips. Use no other edges. All edges are marked, there is no four-clique, and the neighbourhood union is a safe disjoint union of edges and pentagons. Each link has an odd cycle. The disjoint-row graph is exactly $D$.

With no deletion take $F=D$ and $p-\alpha(D)$ copies of the whole request. The rank does not increase. In fact it is unchanged because all base vertices together attain the original rank. To see this, a selected label or private tip costs at least three vertices of its private pentagon and there are only two such tips per pentagon.

For comparison, partition any subset of these same labels into groups with disjoint rows within each group as in [the previous construction](SafeNeighbourhood.md#4-a-restriction-inside-every-smaller-cap-remainder). Even after at most $M(p)$ exterior deletions each group must be a clique of $D$, hence has size at most two. Their total gain is at most $\nu(D)\le p/2$ since $M(2)=5$. Beyond that deletion budget even $M(p)$ recovered vertices cannot compensate, by disjoint union. Taking $D$ a sequence of triangle-free extremizers with $\alpha(D)=o(p)$ by the [unbounded ratio construction](ReturnSlots.md#2-a-recovery-theorem) gives a gap of at least $p/2-o(p)$. No optimality over other methods or first-failure order is claimed.

[Checks](cover_requests.py) test the decoder, its obstruction and the controls. These are symbolic paper proofs. The unresolved existence question is whether some return and graph of added edges pay (4) in a first failure.
