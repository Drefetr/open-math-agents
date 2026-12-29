# Alternating bare contacts

These are paper arguments under the minimum-marked hypotheses of [the report](README.md), except for the explicit example. Use the full intrinsic family after each erasure. The covering arithmetic in §2 is checked separately in [Slots80.lean](Slots80.lean).

## 1. Many centres at once

Erase a marked edge $e$ and a chosen set $D$ of bare pairs. Let $H=G-e-D$, let $\mathcal W$ be its safe $(C+1)$-sets, and let $K=\bigcap\mathcal W$. For $t\notin K$ allow as colours all $k\in K$ far from $t$ in $H$, forming a list $L(t)$. A proper list colouring of $H[T]$, $T\subseteq V\setminus K$, gives the simultaneous additions $t\,c(t)$ for $t\in T$. One new edge cannot complete a triangle by farness. Two would require adjacent targets of the same colour, and three are excluded by bipartiteness. Each new edge kills exactly the witnesses containing its target.

Consequently **no properly list-colourable set hits every witness**. This includes arbitrary matchings to compulsory points, allows repeated colours, and can use compulsory tips as well as the endpoints when $D=\varnothing$. For example a transversal $T$ with an ordering in which each $t$ has fewer earlier neighbours than $|L(t)|$ gives descent by greedy colouring.

There is a simultaneous quantitative form. Choose a properly list-coloured domain hitting the most witnesses, then of least size. Each target $s$ has a different witness meeting the domain just there. For every unhit $W$ and $t\in W\setminus K$, every colour of $L(t)$ already occurs on a neighbour of $t$ in the domain, or we could add $t$. Thus
$$
 |L(t)|\le \min\{|\mathcal W|-1,\ d_H(t)-d_{H[W]}(t)\}.
$$
More precisely the far pairs of $H$ from $W\setminus K$ to $K$ are covered by the rectangles $(N_H(s)\cap (W\setminus K))\times\{c(s)\}$, with distinct witness charges across the rectangles. The selected targets lie outside **every** surviving witness.

## 2. A binary choice per bare pair

Suppose $e=xy$ and all edges of $D$ are incident to $x$. In $H$ take $k$ disjoint slots $u_i v_i$, all away from $x$, inducing exactly a matching of bare edges. Both ends of each slot must be far from $x$ in $H$. One useful choice is $D=\{xu_i:1\le i\le k\}$ originally bare, so keeping $xu_i$ or changing to $xv_i$ is a genuine exchange. The lemma also works with $D=\varnothing$. All labels may belong to one marked component.

Every $W\in\mathcal W$ contains $x$, since a set omitting $x$ would have been safe originally. Moreover $W-x$ is an original top. Write $Q$ for the $2k$ slot vertices and
$$
 h=\max\{|R|: R\subseteq V\setminus(Q\cup\{x\}),\ R+x\text{ safe in }H\},
 \qquad L=C-h .
$$
Use safety in $H$ throughout this maximum. We have $h\le C$ by deleting $x$ from each candidate. The slot trace $W\cap Q$ uses at most one vertex of each pair and has size $r\ge L$.

For each of the $2^k$ choices of one endpoint per slot, install the star from $x$ to those endpoints. These contacts are jointly legal by the induced matching and farness. Some $W$ must survive or the marked count drops. A trace of size $r$ survives precisely $2^{k-r}$ choices, since each occupied slot forces the opposite contact. Summing over **distinct** traces gives
$$
 \sum_{\text{distinct traces }T}2^{k-|T|}\ge2^k,\qquad
 \#\{T\}\ge2^{C-h}. \tag{4}
$$
Thus there are at least this many different intrinsic witnesses and different original tops. At $h=C-k$ all full patterns occur. With $D=\{xu_i\}$ this realizes every subset of $D$ as the exact support of old bare pairs in a witness. Only the empty support gives witnesses of the single marked erasure by itself. For general $h$, for each index subset $I$ choose the new contacts $xv_i$ on $I$ and $xu_i$ off $I$. Some witnessed support then uses a subset of $I$ missing at most $k-L$ indices of $I$.

### A further restriction from simultaneous contacts

Call a slot eligible if one endpoint is far in $H$ from some member of $K\setminus\{x\}$. No slot vertex lies in $K$ since its single new contact to $x$ would hit everything. On **every** eligible slot join such an endpoint to its chosen compulsory vertex and the other endpoint to $x$. The two colours on the slot are different. Choose just one $x$-contact on each remaining slot. This is a proper list colouring as in §1. A survivor avoids every eligible slot, since all the centres are compulsory. Therefore at least $L$ slots have **both** endpoints within distance two of **every** other compulsory vertex. Even among witnesses missing the eligible slots, (4) holds with $k$ replaced by the number of remaining slots and the same lower bound $L$. Failure of either test gives an explicit descent. In particular at full occupancy even a single eligible slot suffices.

## 3. Feasibility before erasing the mark

Now start at minimum bare size at fixed $P$, take $k>0$ and $D=\{xu_i\}$ as above, but require the same induced slots and farness in $G-D$. Reinstall one $x$-contact per slot. All orientations have the right triangles, but only some may satisfy the cap.

**Feasible orientations form an independent set in the cube.** In a feasible orientation each contact is critical by minimal size. After removing that contact, any witness contains $x$ and the freed endpoint. It cannot contain the endpoint's bare mate. Flipping this one bit leaves that witness safe. Thus no single flip through feasible hosts is possible, although a simultaneous exchange may pass the tests of §1 of the report.

There are at most $2^{k-1}$ feasible orientations by pairing along one coordinate. At equality every edge of the cube joins a feasible to an infeasible orientation, since the feasible vertices alone account for all edges by regularity. Connectedness forces a parity class. Each safe $(C+1)$-set of $G-D$ survives on a nonempty subcube of infeasible orientations. This subcube must then be a singleton, as the other parity class also has no internal edge. Consequently every such set occupies all slots and the infeasible orientations need at least $2^{k-1}$ distinct traces.

## 4. Sharpness of (4) in a spanning marked component

This control has no minimum-marked hypothesis. It shows exactly what the binary choices alone can force. For $k\ge1$ begin with the triangles
$$
 xyz,\quad xzu,\quad yzv,\quad uu_1u_2,\quad vv_1v_2.
$$
For each of $2k$ endpoints $s$ use fresh $p_s,q_s,r_s$ and add the triangles
$$
 p_s\,q_s\,r_s,\qquad u_1u_2p_s,\qquad p_s\,q_s\,s .
$$
Pair the endpoints into the $k$ bare slots. Add no other edges. These are all the triangles, by the private neighbours of each endpoint and the lack of edges between distinct private triples. There is no $K_4$ (the common neighbours of each edge shared by triangles are independent). The marked graph is connected and spans. The order is $9+8k$.

Write $C=6+5k$. At most two vertices of each of the disjoint triangles $xyz,uu_1u_2,vv_1v_2,p_s\,q_s\,r_s$ and at most one per slot can be selected. This gives the cap. Erase $xy$, leaving $xz,yz$ marked. An over-cap set must now use $x,y,z$, hence omit $u,v$, take $u_1,u_2,v_1,v_2$, omit each $p_s$, and take $q_s,r_s$ and one endpoint of every slot. All these sets work. Dropping $x$ gives the original cap with equality. Here $h=C-k$ and exactly $2^k$ traces occur. Equivalently begin with one bare $x$-contact in each slot and erase those contacts together with $xy$. The initial cap stays $C$ since the tops omitting $x$ remain safe.

Every binary reinstall leaves exactly one witness. Yet on the first slot $s,t$ alone the matching $v_1s,v_2t$ is jointly bare after the erasures and meets the entire family. Indeed the pairs are far and disjoint, and every witness uses both $v_1,v_2$ and one of $s,t$. This is a strict marked descent off the endpoint stars. The control lies below first-failure order by $M(C)\ge4C-4$ here. [Checks](Checks.md) gives two independent finite verifications for $k=1,2$.

## 5. Exact use across a cut

Let $A,Z,B$ be a cut in the original host and $e$ internal to $A$. For this paragraph take $D=\varnothing$. Fix $Y\subseteq Z$ safe in the edited graph. Denote by $a_Y,b_Y$ the largest sizes of selections **from the shores** compatible with $Y$ in the original ambient safety tests. Denote by $a'_Y$ the corresponding $A$ maximum using $G-e$. These quantities exist. The lost triangles contain both ends in $A$ and every new bare pair meets $A$, so $Y$ was safe and the $B$ test is unchanged. Then
$$
 a_Y+b_Y+|Y|\le C,\qquad a'_Y\le a_Y+1 .
$$
The first uses anticompleteness and the second drops an endpoint if necessary. The witnesses meeting $Z$ exactly in $Y$ occur precisely at equality in both bounds. They form the Cartesian product of all edited $A$ maximizers with all original $B$ maximizers, with $Y$ adjoined.

Thus to test any proposed jointly legal crossing graph after the erasure, use each tight $Y$ and every edited maximizing $A$ part $U$. Its new neighbours in $B$ must hit **every** corresponding $B$ maximizer. Passing all these tests gives descent. The maximizers are computed before the additions. If bare contacts are first sacrificed the two displayed bounds can fail and one must recompute all compatible sizes totalling $C+1$.
