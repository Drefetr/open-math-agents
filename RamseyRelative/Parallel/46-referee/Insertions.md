# The two-insertion question has a negative answer

**Theorem.** For every integer $d\ge1$ and every sufficiently large integer $C$ there is a finite K₄-free host $G$ of exact safe cap $C$ with no full good signing. Every execution of the actual adaptive trials deletes the same independent set of $d$ roots and stops. Put $g=d-1$. For **every** good signing of the common remainder $F$, each root separately has the full two-pentagon formula of 31 on its terminal marked neighbours. Each of its ten clauses is individually removable. On **each** sign of each signing the following holds.

| Old erasures | Old insertions | Gain at cap $C$ |
|---|---|---|
| 0 | Arbitrarily many allowed | Maximum exactly $g$ |
| At most 1 | At most 1 | Maximum exactly $g$ |
| 1 | 2 | At least $g+1$ |
| 2 | 0 | At least $g+1$ |

Take **$d=3,g=2$**. There is a common unchanged pair. Even allowing **every** old nonedge as a possible insertion and an unlimited insertion budget cannot pay the third vertex. With two old changes the only possible type of successful repair is two erasures. With one erasure the sharp number of insertions needed is two. Both successful constructions retain the pair and work with the same choices on both signs of every terminal signing. The impossibility statements allow arbitrary reselection, all old labels as contacts and all internal new graphs.

This is a different host from [the referee report §6](README.md#6-two-insertions-also-attain-the-next-vertex-when-dge2). There a second copy in the same layer supplied a group extra with no common neighbour with the first centre. Here the private layers have just **one** primary core. The other $d-1$ noncolourable cores sit among the targets. Deleting their roots frees exactly the labels that pay the original gain. This separates the insertion question from the unrestricted two-old-pair conjecture.

## 1. One primary core and two private layers

Use the finite sender core $Q$ of [Inputs §§1–2](Inputs.md) with root $a$, order $q$ and $\ell$ triangles. Put $L=Q-a$. Its only root neighbours are the nine link points in the core. The core is K₄-free, has only marked edges, and admits a good colouring after deleting $a$. Every good colouring off $a$ forces words $01010,10101$ on the two cycles meeting at 0, up to inversion. The two initial spoke values fail on opposite cycles. After dropping one clause, alternate on the intact cycle with the closing equal pair opposite its closing edge colour, then properly colour the remaining path from the shared spoke. In particular the formula is the full minimally inconsistent one, five clauses of each sign.

Build the simple two private layers $Y_0,Y_1$ of [README §2](README.md#2-reconstructing-a-layer) on this same $Q$, using **one copy** there. There are no $Y_0$–$Y_1$ edges. The switches in this proof are complete bipartite, with no 13-vertex switch lemma required. Write $b=|Y_i|$, $k$ for the single-layer cap on $Y_i\cup Q$, and $s$ for that layer's nonswitch order including $Q$. Use equal parameters with every shore larger than $s+3$. All edges outside $Q$ so far are bare. We recall the data needed below.

* The selector $T$ has a marker $p_v$ adjacent to each respective core vertex, a leaf for each core triangle and tree pairs. The group $G_t$ includes $t$ and extras $E_t$. A pattern gives the occupied shores, its set $P$ recording the 1-bits. A proper pattern has an independent pattern set $Z_P$ with one vertex assigned to every core point and the surplus assigned to $a$. Write $z(P,v)$ for the unique one assigned to $v\in L$. It sees $v$, the opposite shores to $P$, and all of the group at the first omitted coordinate $t_P$ except $p_v$ if $t_P=p_v$.
* Every private point belongs to a host-independent $k$-set in its $Y_i$. Fix such a **default** $T_i^*$ using all shore-1 points, all extras, all markers and one point per tree pair. In a proper pattern one can take the full chosen shores, allowed extras, a maximum of $T[P]$ and all of $Z_P$. In particular this gives a private $k$-set $T_i^\emptyset$ with every bit 0. Both the full and proper nonswitch bounds are the same $c=k-\sum_t k_t$, where $k_t$ is a shore size. In the full pattern **each absent extra costs one unit**, since the selector bound is independent of those extras.
* On either signed side in $Y_i\cup L$, any independent subset misses a $k$-set independent on that side. The construction in README §2 chooses opposite shores at touched switches, and otherwise bit 1 when the group is missed. A proper-pattern response is a private maximum or exchanges $z(P,v)$ for $v$ when $t_P=p_v$. The root exception returns to the full pattern. A full response uses all 1-shores and extras and $L_{axy}\cup\{x,y\}$ for a missed opposite link edge. Here $L_W$ consists of the leaf of triangle $W$, one compatible member per tree pair and all markers outside $W$. The only host edges in $L_W\cup W$ are the triangle edges.
* For a triangle $W$ in $L$, full shores and extras together with $L_W\cup W$ give $k+1$ points whose only host edges are those of $W$. This will test a simultaneous erasure and insertion inside the core.

Call these responses and triangle witnesses the inner sets. The following two elementary facts make the use of just one primary core important.

**Private pairs.** Any two private points of any one inner set occur together in some host-independent private $k$-set. For a proper response undo the possible exchange. For a full response or triangle witness the two points are in groups or on shore 1. Choose the proper pattern containing just their at most two coordinates. Inside $T[P]$ any requested selector point can be included in a maximum, and if two are requested they are independent. This proves the claim, including group extras and the two points being in the same switch.

**Private and core pairs.** For a pair $y\in Y_i$, $v\in L$ within an inner set there is a common neighbour using only bare incidences in that layer. At a group point $y\in G_t$ use $z(T-\{t\},v)$, since the only omitted incidence would be $p_v$ which cannot be in the inner set with $v$. At a switch point use $z(P,v)$ with opposite bit there and $P$ proper. A pattern point with $v$ occurs only in the exchange case at $t_P=p_v$. Every remaining pattern point there sees $p_v$, which sees $v$.

## 2. An outer construction with split prescriptions

Start a target set $Z$ with a matching of $e$ auxiliary edges. Choose the edges and their prescriptions by the following rule. A prescription $D_i(t)$ always denotes a host-independent $k$-set in **$Y_i$**, seen by the class point $u_{1-i,t}$. This reverses the index of $B_{1-i,t}$ in the previous report.

1. For each layer $i$ and each $y\in Y_i$, give $y$ two distinct auxiliary edges of its own. At both ends $t$ of each use $D_i(t)$ a private $k$-set containing $y$ and $D_{1-i}(t)=T_{1-i}^*$.
2. For each pair in $Y_i$ contained in a private $k$-set, allocate another auxiliary edge with such a set as $D_i$ at both ends, again leaving the other prescription default. Also allocate a separate edge for $T_i^\emptyset$ in each layer. All allocated edges are disjoint.

Thus $e\ge4b\ge k+4$. Every point has at least four distinct prescribed contacts. At every label **at least one prescription is default**. The second rule is just a finite definition on already given private graphs. It requires no enumeration of all possible extensions.

Put $g=d-1$ further disjoint copies of the whole marked cone with its senders in $Z$, including their roots $a_1,\ldots,a_g$. They have no other edges yet. Every target has a distinct label $t$ and is denoted $z_t$. Give all nonauxiliary labels two default prescriptions. Put $m=|Z|$ and create independent classes $U_0,U_1$ of size $m$ with cross edges at unequal labels. Join $u_{i,t}$ to $z_t$ and to all of $D_{1-i}(t)$. No target sees either private layer. There is no class-to-core edge into the primary $Q$.

Let $h$ count the host so far. Add $10h$ further targets at **each** root, including $a$, with an edge just to that root before class incidences. Permit any further neutral targets. Each new target has its own label and the same nonauxiliary class rules, updating $m$. With $D=\{a,a_1,\ldots,a_g\}$ set
$$
 n=q+2b+3m,\qquad F=V(G)-D,\qquad N=n-d,\qquad C=m+k .
$$
Neutral targets attain every sufficiently large integer $C$ for fixed $d$. On $F$ the class labels of the $g$ deleted target roots are **free**. All other labels still have a target and are called private. In particular $|Z\cap F|=m-g$.

**Marking and cap.** The only triangles are in the $d$ marked cores. A class point sees a single target, a private independent set and opposite class points of different labels. These sets are pairwise anticomplete within its neighbourhood. A new target at a root has no common class neighbour with that root, even when the root itself is a target. Thus all added edges across the pieces are bare, the host is K₄-free, and the full marked links are unchanged. The roots are mutually nonadjacent.

With just $U_i$ represented, charge each selected target to its missing label and each selected $y\in Y_{1-i}$ to one missing label of its own first auxiliary edge. Both end labels are absent and at most one was charged to a target. The charges are distinct. These parts with $U_i$ cost at most $m$. On $F$ one can include the number of absent free labels in this same budget, since no such label is charged. The remaining $Y_i\cup Q$ costs at most $k$. With both classes or neither the ambient safe bound is $2+m-e+2k\le C$, counting the primary core twice if needed. The host-independent $U_i\cup T_i^*$ proves equality.

**Actual walk.** Freeze all markings. Since all triangles are internal to disjoint cores, a minimal noncolourable marked witness lies in just one. Every untouched core supplies a witness containing its root and all nine link points by [Inputs §2](Inputs.md). The off-root graph is colourable. Hence before each step every surviving root has live marked degree $M=9$. Its bare degree into the remainder is at least $10h$, and a nonroot live point has both degrees at most $h$. The later targets and class points add no contact to nonroot core points. The primary root has its two layers' marker and surplus assignments in addition to the $10h$ contacts. Each target root has just two class contacts in addition to the $10h$ contacts. Thus the primary root strictly wins first, and the surviving target roots tie thereafter.

As in [Trace19](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean) and README §3, the first trial maximizes $2M+4B$ and the second maximizes $3M+2B$ for bare degree $B$. With two or more roots the first trial cannot stop. It consumes **no deletion**. The second choice in the same remainder deletes one winning root and another intact core remains. When just one root remains the first trial succeeds. All ties have this outcome, giving $d-1$ nonterminal deletions and a final deletion. In particular these are genuinely three deletions for $d=3$. There is no full good signing. After deletion the off-root signings combine and may invert independently. No assertion about other live choices is needed.

## 3. Both class contacts are compulsory

Fix an arbitrary good terminal signing and one of its sides $H$. Take any final old graph $K$ obtained either by additions alone or by at most one erasure and at most one insertion. Only $K$ must be triangle-free and have independence at most $C$. A new row $R$ must be independent in $K$ and hit every independent $C$-set (top) there. Intersecting rows cannot be adjacent as new vertices, so must jointly hit every independent $(C-1)$-set (near).

If two old labels have a common neighbour by edges still present in $K$, they cannot be joined in $K$. All uses of this observation below concern **retained paths**, without imposing conditions on an intermediate graph.

**Protections.**

* Within $U_i$ two points have at least $m-2$ common opposite class neighbours. Between $U_i$ and $Y_i$ there are at least three such common neighbours by the four prescribed contacts. Private pairs from an inner set have two common class neighbours by the second allocation rule. These protections all survive a single erasure. In particular every $U_i\cup D_i(t)$ remains independent.
* For $u_{i,t}$ and $v\in L$ there is a path through $D_{1-i}(t)$. Otherwise the private $k$-set together with $v$ would be independent in the host in that layer, impossible by its cap. All edges from $v$ into that layer are bare. Such protection could be lost by an erasure at $u_{i,t}$ into $Y_{1-i}$ or between $v$ and $Y_{1-i}$.
* The private–core protections of §1 stay entirely within $Y_i\cup L$ and use no edge internal to $L$. An opposite primary link edge has a common neighbour in $L$ on sign $H$. Otherwise it could change colour off the root and the assignment dropping just its clause would extend through the root, contradicting noncolourability.

**First consider additions only.** Every response to an independent row restricted to $Y_i\cup L$ in $H$ is still independent in $K$ by the protections above. Its only possible pair of core points is an opposite link edge. Every row independent in $K$ was independent in $H$. If it missed $U_i$, the response together with $U_i$ would give a missed top in $K$. This proves both compulsory contacts for arbitrary additions.

**Erasure inside $L$.** The edges of $K$ on *host pairs* inside $L$ give one colour of a new good signing there. Indeed every host triangle $W$ in $L$ must contain a retained or inserted edge of $K$. If it contained none, the $k+1$ witness of §1 together with $U_i$ would be independent, by the displayed protections. Every pair of core points in that witness lies in $W$ itself. This would exceed $C$. Nor can all of $W$ be present by triangle-freeness. The resulting signing on $L$ must have the same link orientation, since reversing the two-pentagon words deletes five present link edges. Consequently neither link erasure nor link insertion can occur. With the link unchanged the disjoint response proof still applies, including to a row using both endpoints of an erased nonlink edge. Its only independence check on two core points is on the link. All the protections needed to complete those responses with $U_i$ are intact.

**One erasure outside $L$, at most one insertion.** Both primary link signs are unchanged because their protecting centres remain. We give the details covering simultaneous changes.

1. A row cannot miss **both** classes. If the row is independent in $H$, take a disjoint response on each layer completed by its class. The two tops can overlap only in $L$. No one insertion can destroy both, because an insertion within $L$ cannot destroy either. If the row spans an old edge it spans only the erased edge. If that edge lies in neither $Y_i\cup L$ internally, the same two responses exist for the restrictions, and the argument still works. Otherwise it is internal to one $Y_i\cup L$ and touches $Y_i$. Take the other layer's response. All its protections survive except possibly those from $U_{1-i}$ to $v$ when the erasure joins $Y_i$ to $v\in L$. But then $v$ is in the row and absent from the disjoint response. This proves the claim.
2. Suppose the row contains $u_{i,t}$ and misses $U_{1-i}$. It misses $D_{1-i}(t)$ as well unless an edge from $u_{i,t}$ to that set was erased. In the intact case $U_{1-i}\cup D_{1-i}(t)$ is a missed top. In the exceptional case use the disjoint response for $Y_{1-i}\cup L$ completed by $U_{1-i}$. The erasure lies outside that induced test. The private pairs still have redundant protection, and the paths from $U_{1-i}$ to $L$ go through $Y_i$, unaffected by the erasure. The response remains a missed top.

All possibilities therefore force contacts on both sides of the class bipartition.

## 4. Counting arbitrary new vertices

For one row put $A_i=\{t:u_{i,t}\in R\}$, now nonempty. If no unequal cross edge was erased, $A_0=A_1=\{t\}$. For a private label, at least one of the two class points retains **all** its original edges to the other class, its prescription and its own target. Its old neighbourhood is a top of size $(m-1)+k+1=C$. That neighbourhood is still independent by triangle-freeness of $K$ and missed by the row. This rules out the label. For a free label the same argument gives a missed near of size $C-1$, using one common intact direction for all rows at this label. Repeated rows at the label intersect and cannot coexist. This already proves the arbitrary-insertion bound.

Now let the sole erasure be $u_{0,p}u_{1,q}$ for $p\ne q$. Apart from diagonal projections the only possibilities are
$$
 (\{p,q\},\{q\}),\qquad(\{p\},\{p,q\}),\qquad(\{p\},\{q\}).
$$
Indeed each unequal ordered pair must be $(p,q)$ and the reverse is still forbidden. Diagonals have an intact centre and must be free. In the first doubleton case $u_{0,q}$ has its whole old neighbourhood, since $p\ne q$, so $q$ must be free. In the second case use $u_{1,p}$ to force $p$ free. Charge these rows to their singleton labels and diagonals to their common label.

Only the unequal singleton projections require a separate argument. Their two missed nears are
$$
 P_0=(U_0-\{u_{0,p}\})\cup D_0(q),\qquad
 P_1=(U_1-\{u_{1,q}\})\cup D_1(p).
$$
They are independent by §3, and all displayed prescription contacts are intact. If $p$ is private, its target $z_p$ is excluded by the row and could originally complete $P_0$. Likewise a private $q$ gives $z_q$ for $P_1$. The two proposed completions are disjoint, so a single insertion cannot spoil both. Thus at least one label is free.

* If both are free charge $p$. The first near uses $T_0^*$.
* If only $q$ is free, $D_0(p)$ cannot equal $T_0^*=D_0(q)$, since otherwise $P_0\cup\{z_p\}$ would lie in the intact neighbourhood of $u_{1,p}$. As at least one prescription is default, $D_1(p)=T_1^*$. Charge $q$ using the second near.
* If only $p$ is free, the symmetric argument forces $D_0(q)=T_0^*$. Charge $p$ using the first near.

All rows charged to $p$ have the same singleton on side 0, meet at $u_{0,p}$ and miss $(U_0-\{u_{0,p}\})\cup T_0^*$. Those charged to $q$ have the corresponding common singleton and missed near on side 1. For every other repeated charge the diagonal argument applies. Hence charging injects the entire family into the $g$ free labels. No step assumes that the new vertices are mutually independent or that any particular successful pair was kept.

## 5. Attainment and sharpness

**Unchanged gain $g$.** Use an independent new vertex at each free label $t$ with row $\{u_{0,t},u_{1,t}\}$ and no other contacts. Each row is independent. In the single-class count in §2 each selected vertex charges its missing free label. With both or neither class the count is $2+(m-g)-e+2k+g\le C$. These rows work in every signing.

**Two bare erasures.** In each private layer erase one edge of a switch and give one more vertex the four endpoints as its row. This row is independent. Use no new internal edges. If both shores of the damaged switch occur, only its two erased endpoints occur there, so the shore size gives slack even allowing the entire nonswitch order $s$. An empty switch also suffices. Otherwise the one-shore pattern argument still applies. If the extra vertex occurs the occupied shore of the damaged switch loses at least one point. Thus each layer including $L$ contributes at most $k-r$ where $r$ indicates selection of the extra vertex. The class charge is unchanged. This pays all subsets, including those with $r=0$.

**One erasure and two insertions.** Choose $p$ on the dedicated auxiliary edge of layer 0 with $D_0(p)=T_0^\emptyset$ and $D_1(p)=T_1^*$. Choose $q$ on the other layer's dedicated edge with $D_1(q)=T_1^\emptyset$ and $D_0(q)=T_0^*$. Erase $u_{0,p}u_{1,q}$. Insert $z_p f_0$ and $z_q f_1$, where $f_i$ is any group extra in $Y_i$. An auxiliary target sees only its two class points and its mate. None sees the chosen extra, since the empty-pattern prescription omits all extras. The two inserted edges are disjoint and no triangle is created. Use the following row for the last vertex, with no edges among new vertices,
$$
             \{u_{0,p},u_{1,q}\}\ \cup\
             \{\text{all shore-0 points in both layers}\}.
$$
Both class contacts see full-pattern defaults in the opposite layers, so the row is independent in the final graph.

With just $U_0$ represented and the last vertex selected, label $p$ is absent. It was **not** allocated for charging $Y_1$. If $z_p$ is absent there is one spare label. If $z_p$ occurs the inserted edge excludes $f_0$. Since every shore 0 is forbidden by the row, either a switch is empty or the entire first layer uses the full pattern, which loses at least one by the absent extra. This pays the vertex. With just $U_1$ use $q,z_q,f_1$. With the last vertex omitted the usual one-class charge suffices. In all cases each selected free vertex is still charged separately. With both classes or neither, at most three class points occur after one cross erasure, so even allowing every new vertex gives
$$
             3+(m-g)-e+2k+g+1\le m+k .
$$
No independence assumption is transferred across an erasure. These counts prove the final rank test for every subset of the $g+1$ vertices and every signing.

## 6. Scope for synthesis

The obstruction already works with pairwise disjoint full links. It is uniform over the adaptive ties, terminal signings and signs. The minimum numbers of old erasures and insertions for gain three at $d=3$ have exactly two minimal feasible pairs, $(2,0)$ and $(1,2)$, ordered coordinatewise. A positive theorem with two changes for the whole class must permit **two erasures**. This does not establish that they always suffice, or refute the unrestricted two-old-pair conjecture. It supplies no obstruction to the unrestricted Ramsey-relative bridge.

The host theorem is a paper proof using the finite line and sender argument in Inputs and the elementary single-copy selector in README §2. The switch certificate of 31 Two is unnecessary. The route uses the published rule, with no new Lean assertion. [Insertion controls](InsertionChecks.md) give an independent finite test of the outer argument.
