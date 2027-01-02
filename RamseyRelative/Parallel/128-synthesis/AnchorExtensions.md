# Extending an anchor group before paying for compression

[AnchorCompression](AnchorCompression.md) prices the removal of groups. We can sometimes **gain** vertices on the groups we keep, at unchanged cap. A group can take a new member and pay for a copy of that member. The copy only needs contacts far from its label. Missing contacts matter precisely on selections using both the label and its copy.

The construction extends the copying rule of [AnchorFibres](AnchorFibres.md) to a host already carrying a rank payment. The copy can spend a missed group, but we may not spend the same miss twice. We give an exact test for the resulting credit, a separate exact test for a fixed template and the simultaneous obstruction at maximum order.

## 1. One installation

Let $H$ be four-clique-free. Safety forbids bare edges and triangles. Take disjoint nonempty groups $D_1,\ldots,D_t$ with independent union $D$. Assume full credit at $c$:
$$
 \sigma(T)=c-|T|-m(T)\ge0,\qquad
 m(T)=|\{i:T\cap D_i=\varnothing\}|
$$
for every intrinsically safe $T$ in $H$. One may first delete any $Y$ from the host, restricting the groups and permitting empty groups. Credit persists since surviving selections avoid all deleted points and a group hit by such a selection stays hit. All neighbourhoods below are recomputed in the remaining $H$.

Take a triangle-free graph $F$ of independence $t$ with $t$ independent anchors indexed by the groups. Write $Q$ for its nonanchors. Call groups co-requested when a site of $Q$ sees both anchors. We may take $|F|=M(t)$, the largest triangle-free order at this cap.

Choose independent labels $P$ outside $D$, assigning $P_i$ to group $i$. For $v\in P_i$ require no contact from $v$ to $D_i$ or any group co-requested with $i$. In particular, one may use labels anticomplete to $D$. Enlarge group $i$ to $D_i'=D_i\cup P_i$ and let each site of $Q$ see all points in its requested enlarged groups.

For $v\in P_i$ define
$$
 B_v=\{u\in D_i\cup(P_i-\{v\}):N_H(u)\cap N_H(v)=\varnothing\}.
$$
Install one copy $z_v$ seeing precisely $N_H(v)\cup B_v$. Copies have no edges to each other or to $Q$. Thus nearby members of the group, including labels with a common neighbour, are left out of the extra contacts.

Every site row of $Q$ is independent. Adjacent sites have disjoint rows, so all its contacts and site edges are bare. Each $B_v$ is independent, disjoint from and anticomplete to $N_H(v)$. Every triangle involving $z_v$ copies one at $v$. No old bare edge gains support and no four-clique is created. In particular safety on the old vertices is **unchanged**. All tests use the same installed graph.

## 2. The exact cost of repeats

For an old safe $T$ let
$$
 L(T)=\{v\in P:T\cap B_v=\varnothing,\ T\cup\{v\}\text{ safe in }H\}.
$$
This is exactly the set of copies selectable with $T$. Indeed bare contacts and opposite edges at $v$ are reproduced, and the added contacts are bare. In particular when $v\in T$ only the $B_v$ test remains. Write $m'(T)$ for misses of the enlarged groups and $q(T)$ for the independence number of sites of $Q$ whose rows miss $T$. Then $q(T)\le m'(T)$ by adjoining all hit anchors. The exact cap is
$$
                 \max_T (|T|+|L(T)|+q(T)).                        \tag{1}
$$
All passing copies can coexist with every permitted site selection.

We can eliminate the absent-label tests entirely. Set
$$
 r_i(T)=|\{v\in P_i\cap T:T\cap B_v=\varnothing\}|,\qquad
 U(T)=\{i:T\cap D_i=\varnothing\}.
$$
For an independent site selection $I$ in $Q$ let $J(I)$ be the indices of its requested anchors. The exact cap is also
$$
 \boxed{\max_{T,I:\ J(I)\subseteq U(T)}
       \left(|T|+|I|+\sum_{i\notin J(I)}r_i(T)\right).}            \tag{2}
$$

**Upper bound.** In an actual safe selection retain the old points and project every chosen copy onto its label, counting the label only once. The result $T$ is safe in $H$ by independence of the labels and the copy test. Requested groups contain no old selected member, though they can contain projected labels. Every double occurrence is in an unrequested group. Its label $v$ still misses $B_v$ after projection. Indeed any newly projected peer $u\in B_v$ would have $v\in B_u$ by symmetry, contradicting selection of $z_u$ alongside the old $v$.

**Attainment.** Start from $T$. In each requested group replace all selected labels by their copies. No point of $D_i$ is selected there. Even if those labels exclude one another through the extra contacts, none remains as an old point, so all their copies pass. In every unrequested group keep the old labels and also take the $r_i(T)$ copies. The copies do not interfere. This realizes (2).

In particular the exact condition for full credit on the enlarged groups before adding $Q$ is
$$
 \boxed{\ \sum_{i\notin U(T)}r_i(T)
             +\sum_{i\in U(T)}(r_i(T)-1)_+\le\sigma(T)
                \quad\text{for every old safe }T.\ }              \tag{3}
$$
To see this apply (2) to the auxiliary template consisting of $t$ disjoint edges, each with one anchor. Its nonanchors count exactly the misses of the enlarged groups. In a missed old group we can take either all repeats or the one site representing the miss, whichever contributes more. Simply subtracting one for every group hit only by projected labels would be incorrect when none of those labels can repeat.

## 3. Buying vertices and a simultaneous obstruction

For $k=|Y|$ and original host order $N$ the construction gives
$$
                  N-k+|F|-t+|P|                                  \tag{4}
$$
vertices at cap $c$ whenever (3) holds, or when (2) is at most $c$. For example choose, in each group, labels pairwise without common neighbours, all at distance at least three from that group's old members. Then $r_i$ vanishes on hit groups and is at most one otherwise. Different groups can share neighbours arbitrarily. This requires the initial independence and co-request conditions.

There is no need to prescribe a distance condition when (3) can be tested. For a fixed tentative assignment, its repeat counts are **not** monotone in the set of labels installed, since a peer can itself suppress a repeat. A hereditary sufficient rule is to compute $B_v$ using only $D_i$ and to allow at most one label per group. More generally the following exact simplification handles arbitrary subfamilies: in computing (2) or (3) for a subfamily, use the corresponding restricted $B_v$ and the original $T$ domain. No test on different exterior graphs is needed.

For example, apply this after collapsing $h$ groups by [AnchorCompression](AnchorCompression.md), assuming its full-credit test on the retained groups. With $F$ extremal on the remaining $t-h$ anchors, a successful extension adds $|P|$ to the score difference in (3) of that paper. Thus if the original completion has order $M(c)+e$ and smaller-cap comparison holds, the total paid compression cost (including any further deletions) must be at least
$$
             e+\Delta_h(c)-\Delta_h(t)+h+|P|,\qquad
             \Delta_h(z)=M(z)-M(z-h).
$$
This uses no hypothesis on individual jumps.

**Exact obstruction.** Let $L(c)$ denote maximum four-clique-free order at cap $c$. If (4) exceeds $L(c)$, then in one old safe $T$ and one independent $I$ with $J(I)\subseteq U(T)$ we have
$$
        \sum_{i\notin J(I)}r_i(T)>
            \sigma(T)+|U(T)|-|I|.                                \tag{5}
$$
Here $|I|\le |J(I)|$ by adjoining unrequested anchors. Each repeat in a hit group requires every selected old group member to have a common neighbour with that label in $H$. Repeats in the same missed group are pairwise at distance two. These statements concern actual points of one selection, not different witnesses for different conflicts.

At an exact maximum-order completion without further deletion, test just one label $v$ in group $i$. Failure forces all of the following at once:

* $T$ contains $v$, has zero slack and hits $D_i$.
* Every point of $T\cap D_i$ is at distance two from $v$.
* $I$ together with the anchors of the hit groups is a maximum independent set of $F$, with exactly those anchors.

Indeed (5) forces $r_i=1$, $i\notin J(I)$ and $|I|=|U(T)|$, so $J(I)=U(T)$. In particular every exterior vertex anticomplete to $D$ must have such a witness for **each** group and every choice of extremal anchored template. The vertex and group may be fixed before the template is chosen.

## 4. A strict gain with nearby essential contacts

Use a path $e,a,b,g,f,d$ in that order. Add edges $vy,yd,ys,vw,vg$ and use the group $\{d,e\}$. This graph is triangle-free. The path contributes at most three, $\{v,w\}$ and $\{y,s\}$ at most one each. Omitting both group members costs at least one on the path. Thus (1) of AnchorCompression holds at $c=5$.

Both contacts are essential. The maxima $\{a,g,d,w,s\}$ and $\{e,b,f,w,s\}$ hit opposite singletons, so neither can be dropped from the group. The label $v$ is at distance two from $d$, and $B_v=\{e\}$. A repeat in a hit group requires $v,d$ present and $e$ absent. Then $g$ is excluded and the path contributes at most two, giving the required unit of slack in (3). Hence we gain one vertex despite the distance-two obstruction and without shrinking the group.

Take $t$ disjoint copies with separate groups and labels. Slack adds, so all $t$ extensions work simultaneously with **any** anchored extremizer. The order is $10t+M(t)$, since we add $t$ copies and $M(t)-t$ nonanchors to the $10t$ old vertices. The cap is $5t$. This is an operation control below first-failure order. It does not address the existence of the credited groups at that order.

The [checks](anchor_extensions.py) compare the projections with intrinsic safe rank and test the essential-contact control.
