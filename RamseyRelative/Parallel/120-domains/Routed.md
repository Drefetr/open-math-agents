# 120 supplement IX · Routing the blockers and changing the tips

**Paper result.** In [Coupled](Coupled.md) the exchanged tops gave disjoint paths, and a separate matching supplied distinct blockers. Section 1 realizes both assignments on the **same paths**, with a prescribed missing demand on each side. Sections 2–4 give another repair test. For each direction of change of a disputed base some tip must individually resist recolouring. Section 6 excludes even two individually blocked arms together when the shared forced set has no further conflict and the other tips admit compatible repairs. One cannot distribute the obstruction to a given direction over several individually repairable tips. For a private such tip, each end forces a whole incoming cycle and a pair of incompatible changes. The two types of incompatibility can be separated using positive and negative live sets. The vertices of forced cycles also constrain which path ends can pay for which demands.

These are conditional exclusions. We do not assume that the reused witness is the only pin, that it supplies an obstruction just because it pins, or that a negative-side exchange path is an implication walk.

## 1. Assigning the paths at both ends

In a graph $K$ with independence number $q$ take maximum independent sets $X,Y$. Write $A=X\setminus Y$, $B=Y\setminus X$, $Z=X\cap Y$. Let $S$ be an independent set outside $X\cup Y$. Fix **any** perfect matching $a_i b_i$ of $A$ to $B$, which exists by [Coupled §4](Coupled.md). In addition make a single index for each member of $Z$, with $a_i=b_i$ that member. There are $q$ indices. Use arcs $i\to j$ for $i\ne j$ when $b_i a_j$ is an edge. The common indices are isolated in this graph.

**Routing lemma.** There exist $|S|$ disjoint index paths with the following labelling. Each member of $S$ occurs once as a left label and once as a right label. The initial $a_i$ is adjacent to the left label, the final $b_j$ to the right label. A singleton common index can carry one assignment. On the difference each path expands to an odd path alternating matching edges with nonmatching edges, beginning and ending with matching edges. The correspondence between the two copies of $S$ is a permutation, not necessarily the identity.

**Proof.** Add a left and a right node for each demand, with arcs into the allowed starts and from the allowed ends, respectively. Give every node capacity one, including the labels. If a separator deletes $k$ indices and $l,r$ left and right nodes, at least $|S|-l-r$ labels survive on both shores. Choose $b_i$ on the indices reachable from surviving left nodes, $a_i$ on the other surviving indices. There are no edges between these choices by reachability. This includes common indices, where either choice denotes the same vertex. Every label surviving on both shores misses the selection. Indeed an adjacent chosen $a_i$ would have been reachable, and an adjacent chosen $b_i$ would reach a surviving right node. Adding these labels gives
$$
 q-k+|S|-l-r\le q .
$$
Thus every separator has size at least $|S|$. Vertex-disjoint path duality (or unit vertex capacities with unrestricted arc capacities) proves the lemma.

**Repeated pin.** Work in the second negative side $K_-$ at rank $q$, with $X=X_v^o$ and $Y=X_v^p$ the critical tops of Coupled §2 for negative spokes $ov,pv$. Here $o,p$ may be **any** two distinct marked negative neighbours of $v$. In each top $v$ is the only side contact of its own centre. Take $S$ to be any subset of $N_{K_-}(v)$ containing $o,p$, even the full neighbourhood. It is independent by triangle freedom and disjoint from both tops. The common index $v$ must carry $o$ on the left and $p$ on the right. Remove that path. The rest simultaneously assign
$$
 S\setminus\{o\}\quad\text{to}\quad S\setminus\{p\}.
$$
There is a chain of assignments from $p$ to $o$, possibly through other demands, and cycles on the other labels. Each leg uses its own indices. For $S=\{o,p\}$ the remaining path cannot be common, by the two unique contacts. For $S=\{t,a,b\}$ at pins $ta,tb$ with $o=t,p=a$, either $a$ routes to $t$ and $b$ to itself, or $a$ routes to $b$ and $b$ to $t$. This enforces distinct blockers on both shores. With $S$ enlarged one cannot insist on these particular pairings.

**Different pins.** For two positive pins $v,u$ of the same second-only edge $op$ take $X=X_v^o,Y=X_u^p$ and any $S$ in the common negative neighbourhood of $v,u$ containing $o,p$. The start for $o$ is $v$ and the end for $p$ is $u$. Neither label $v,u$ is common. With just two demands both routes use difference indices, since any common contact would have to be $v$ or $u$. If $v$ routes to $u$ along one expanded path, that path has length at least three by clique freedom.

## 2. Repair at the tips instead of the two endpoints

Use a closest pair on $D$ as in [Through](Through.md). Let $op$ be second-only. Change its sign to negative in copy two. Its only newly constant triangles are those at its positive pins. The following alternative to the endpoint repair uses **all** these pins, including actual root and exterior tips.

For each violating tip $v$, free all its marked spokes in its own remainder. If $v\in D$, free them in both remainders and identify the old agreeing spokes on $D$ as in Through §1. A wing tip uses only its own copy. Keep all bases fixed with the one change at $op$. In each system the constraint at a base of sign $s$ forbids both spokes having sign $s$. These systems are independent. Distinct tips of $op$ are nonadjacent in the host, so no triangle uses two tips and no spoke is shared. Even in copy one a changed triangle contains at most one freed star.

If every system were solvable we could perform all repairs at once, gaining $op$ and losing no agreement. Consequently **at least one tip has an impossible system**. With the new second-copy constraint at $op$ omitted, the old values solve the system. Thus at an impossible tip both second-copy positions $o,p$ are forced negative in that residual system. Either positive request alone would solve the new constraint. The sign-reversed, copy-interchanged argument applies separately to changing the first sign to positive. Its obstructing tip need not be the same. In particular if every other positive pin admits this star repair, the reused pin must itself pass both forced-value tests.

## 3. The two forced sets at a private pin

Suppose the obstructing tip $v$ belongs to the second wing. On its actual link delete the constraint $op$. For a base $ij$ of sign $s$ with spoke signs $s,-s$ direct $i\to j$. For spoke signs $-s,-s$ record the forbidden pair $ij$. This is the change rule of Coupled §1. Write $F(c)$ for the ancestors of $c$ including $c$ and $F^+(c),F^-(c)$ for its parts by old spoke sign.

For **each** $c=o,p$ the set $F(c)$ contains a forbidden pair. Otherwise flipping precisely these spokes works. Each position still has an incoming arrow by rank-$q$ criticality, since $op$ was a minority base, never the minority-spoke witness for either end. More precisely, for every position $b$ one may take any critical top $X_v^b$ in the side of $bv$. Its set $I_v^b$ of opposite-sign witnesses on that top is nonempty by Coupled §2. Each $d\in I_v^b$ gives $d\to b$ here. Selecting predecessors this way produces an even directed cycle feeding each requested position. All its vertices and all their ancestors must change on that request. This holds for **every** choice of exchanged critical tops. The centre of this link is the pin itself.

For any negative neighbour $b$ and positive neighbour $r$ in the marked link, a negative edge $br$ gives $b\to r$. Hence
$$
 r\in F^+(c),\quad br\in K_-\quad\Longrightarrow\quad b\in F^-(c)
$$
for such $b,r$. In particular a negative demand outside $F^-(c)$ cannot use any forced positive position as a path contact. Bare neighbours of $v$ cannot see a neighbour of $v$ at all. This permits the same exclusion for them.

## 4. Putting cycle positions and ordinary blockers on one routing

First strengthen §1. Allow the independent demand set to meet the tops. Use **closed** contacts, so a label can represent itself. In the separator proof a label surviving on both shores is now absent from the retained set as well as nonadjacent to it. The same count proves the assertion. In particular a demand belonging to the left top must start at itself by independence, and dually on the right.

Take either forced set $F=F(c)$ above. In $K_-$ put
$$
 D_0=N_{K_-}(v)\setminus F^-,\qquad R\subseteq F^+\text{ independent in }K_- .
$$
The sets are disjoint and their union is independent. This follows from the last arrow rule in §3, including the observation about bare edges. Thus for **every** matching of two negative tops there is a single routing for $D_0\cup R$. No member of $D_0$ can be assigned a contact in $F^+$. The labels in $R$ can include the positive positions of a forced cycle after covering any negative chords between those positions. More generally one can take all of $F^+$ except a vertex cover of its negative edges.

For example, take $X_v^i,X_v^j$ for distinct marked $i,j\in D_0$. The common index $v$ is reserved for $i$ and $j$ just as in §1. The remaining routing must handle **all** of $D_0-\{i\}$ on the left and $D_0-\{j\}$ on the right together with $R$ on both sides. If a cycle position of $R$ lies in both tops its common index is reserved for itself. If it lies only on the left, its matched index must begin a path and cannot be used in the middle of any other one. The analogous condition holds on the right. This supplies a joint separator test even if ordinary blockers by themselves have enough paths. When either centre is in $F^-$ the special reservation of $v$ need not apply. One can still use the general closed-contact routing. In particular one must not add incompatible demands from inside $F^-$ to this test.

There is a two-sided version. Use the actual directed graph with **all** bases restored. The only difference at $v$ is the forbidden pair $op$, so the ancestors are unchanged. With signs exchanged, positive neighbours of $v$ outside $F^+$ and any $K_+$-independent subset of $F^-$ can similarly be routed together in $K_+$. Here $op$ must be respected as a positive edge when selecting demands. Thus the two sides pay for the same forced changes. The matchings on the two sides are not identified.

## 5. Which failures of a tip repair can be live?

For either request the exact failure condition of §3 is
$$
 E(K_-[F^+])\ne\varnothing
 \quad\text{or}\quad
 E((K_+-op)[F^-])\ne\varnothing . \tag{1}
$$
Every pair internal to the link is marked, so there is no issue of a bare edge being counted by both sides. The incoming even cycle by itself does not certify (1). It alternates signs at the positions, while a forbidden pair joins equal signs.

The following joint test uses actual maximum sets. Choose any negative top $X$ and any independent $(q+1)$-set $P$ in $K_+-op$, which exists by edge criticality. This latter set contains $o,p$. Either forced set contained by
$$
 F^+\subseteq X,\qquad F^-\subseteq P
$$
repairs the pin. Indeed neither alternative in (1) is possible. Containment is sufficient only. For a more flexible test it suffices to cover the two parts by their respective sets **edge by edge**. If every pair of positive positions in $F$ adjacent in the host occurs together in some negative top, and every adjacent pair of negative positions other than $op$ occurs together in some such $P$, the same proof applies. The witnessing sets may differ between pairs.

In particular if $P$ contains $F^-$ and $X_v^o\cup X_v^p$ contains $F^+$, an obstruction must use a negative edge between opposite difference shores of the very exchange graph of §1. Neither end can be common. Its two endpoints must be on opposite shores of one component. Conversely if no component has forced positive positions on opposite shores, a component exchange contains $F^+$ and the pin is repairable. An exchanged negative top used for containment need not retain a unique contact at either centre. Only use the reserved path conclusions of §§1,4 on tops with the stated contacts.

The two tests can also be used without finding a containing top. For instance if the second alternative in (1) is absent, every obstruction has a negative pair in $F^+$. If deleting one position $r$ covers all those pairs, the routing of §4 must still carry $F^+-\{r\}$ and all of $D_0$ together. A separator below that demand count rules out this configuration. In general the same statement applies to every proposed cover. Failing to route **all** of $F^+$ without checking its independence would not be a contradiction.

**Exclusion for reuse.** Fix one disputed arm pair under the closest signings. If at each positive pin either endpoint request passes the star repair test, reuse on that pair is impossible by §2. For a tip in $D$ use the actual combined system there, not the private-link formula (1). In particular if all other pins are repairable, a shared private pin on two arm pairs must resist both requests for each pair for which the other pins are repairable. For pairs $ta,tb$ the directed graph at the shared pin is identical for both tests. Each deletion drops just a forbidden pair. Thus the single ancestor set $F(t)$ must contain a forbidden pair other than $ta$ and one other than $tb$. If its only possible conflicts are these two pairs, **both** must occur, forcing $a,b$ into $F^-(t)$. The routing tests then use one forced set, with no need to choose separate incoming cycles for the two arms.

## 6. Clearing both apparent obstructions in one change

**Two-arm theorem.** Suppose $ta,tb$ are second-only and pinned positively at the same second private $v$. Compute $F(t)$ in its full link. Suppose every forbidden pair within $F(t)$ belongs to $\{ta,tb\}$. If $v$ is the only positive pin of each base, this configuration is impossible. More generally the exclusion holds with other pins under the compatibility test below. In particular the possibility at the end of §5 with both pairs individually obstructing is excluded for sole pins.

Flip the spokes at $v$ on $F(t)$ and change **both** bases to negative. All unchanged bases split by predecessor closure and absence of any other forbidden pair. On both changed bases the spoke to $t$ is now positive. This works whether or not the other spoke changed. No triangle contains both changed bases since $a,b$ see $v,t$ and hence miss each other. Outside the star only formerly positive pins on these bases could fail. With sole pins this already gives two more agreements at no cost.

For the general test take the union of the other formerly positive pins on these bases. Every such tip misses $v$, and none is an endpoint of either base. If they are mutually nonadjacent, solve each star as in §2 with **both** new base signs imposed wherever present. Feasibility at each is enough. This includes tips common to the two bases, where two separate solutions need not suffice. If some tips are adjacent, freeze every spoke between two of these tips at its original sign in both copies where present. Solve each star under this extra restriction. In addition, for every triangle with two such tips require that the two proposed values on the spokes to the third vertex split the triangle with the frozen edge. The latter is just another binary clause. No triangle has three such tips because they all see $t$. These tests together suffice by checking every triangle touched, and preserving every old agreement among free spokes. They are not necessary if one also allows the frozen edges to change.

**Further changes at the same label.** There is a useful signed count. In the full link of the private $v$, let $F$ be any predecessor-closed set, for instance the union of the ancestors of several requested positions. Let $B_F$ consist of all forbidden pairs inside $F$. Change every base in $B_F$ to its opposite sign and flip the spokes on $F$. Every triangle at $v$ now splits. One may also reverse any other bases whose new spokes are opposite. Write $E$ for all bases changed. No triangle uses two edges of $E$ because $G[N(v)]$ is triangle-free. A different tip on any changed base misses $v$, so in particular lies outside all the changed endpoints.

For each edge of $E$ consider its other tips that had both spokes opposite its old sign. If all such violations can be repaired simultaneously while keeping $E$ fixed at its new signs and preserving the old agreements elsewhere, then
$$
 |\{e\in E[D]:e\text{ originally disputed}\}|
 \le |\{e\in E[D]:e\text{ originally agreeing}\}|.
$$
Indeed a strict reverse inequality improves closest distance. Edges outside $D$ have no cost. For a concrete sufficient test when the other tips form an independent set, solve the separate stars with all edited bases imposed, leaving copy one bases unchanged and retaining the identifications of agreeing spokes. None of these stars changes a base of $E$ or a spoke at $v$. In particular if there are no other violations and every forced conflict is a dispute in $D$, those conflicts cannot be nonempty. This count permits paying for further conflicts with some lost agreements. It does not assume that remote violations are free.

**Counting only unavoidable costs for sole pins.** Suppose $ta,tb$ have sole positive pin $v$ and use $F=F(t)$. Reverse both of them and every other member of $B_F$. If any other reversed base has another minority witness in copy two, the test has located another actual pin (possibly at a different sign). Otherwise, writing $D_F$ and $A_F$ for the disputed and agreeing members of $B_F[D]$ **other than the two arms**, we obtain
$$
 |A_F|\ge 2+|D_F|.
$$
Both arms are counted as gains even if neither is in $B_F$, because the new spoke to $t$ is positive. Thus a return supported by an arbitrary number of sole-pin disputes and at most one agreeing conflict is impossible. The same bound holds when the other violations pass the simultaneous repair test. The argument also works for different arm endpoints by taking the union of the ancestors of one endpoint on each arm. In particular, adding further individually blocked disputed bases at this label cannot by itself pay the two-arm cost.

## 7. Boundary

An exterior tip can resist the combined repair on its own, and the two arms can have different obstructing tips. Even at the reused private label the forced changes can contain other forbidden pairs, compatible with the required path counts. I have no proof that these alternatives are impossible in a first failure. These are paper implications and local checks, without a Lean compilation or a fixed-order search.

## 8. Deterministic controls

Run [routed.py](routed.py) with assertions enabled from the repository root.

~~~text
python -B RamseyRelative/Parallel/120-domains/routed.py
rank eligible 2054 require permutation 140
split links 249 extra reversals 9
~~~

The first control uses two matched pairs, one common index and two external independent demands. It varies both cross edges and the ten demand contacts. To test the rank premise it chooses a subset of demands, chooses retained left indices, then includes every compatible remaining right index. A common point may be represented on either shore, with the same contacts. For each eligible pattern it lists all simple paths (the common index is isolated) and tests disjointness for both permutations. In 140 cases insisting on the identity permutation would fail.

The second control fixes two sole local positive bases at the same negative spoke on a seven-position triangle-free link. It varies the four remaining spoke signs and all seven other base signs, discards nonsplit inputs, closes the common position under predecessors and checks every output triangle after the joint reversals. Nine inputs need further base reversals for this chosen change set. The check concerns just this link, with no assertion about other witnesses in a full host.
