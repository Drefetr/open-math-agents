# Compensating a whole active batch on several bases

Fix any constant number of prescribed near-maxima in one maximum-order graph at the least failing cap. One can choose $\Theta(C/\log C)$ independent labels in any fixed positive-density region. Give them **unit** copy requests. In successive rounds, disjoint batches covering a positive fraction of these labels have the following properties.

* Each batch $A$ is exactly the label trace of one original safe $S$ with $C-|S|<|A|$.
* Every label in $A$ has $\Omega(\log C/\log\log C)$ disjoint compensation records **on each prescribed base**, all witnessed by that same $S$. These records can be chosen disjoint over the labels and bases within the round, with all triangle points included.
* One record per label per base can be reserved disjointly across all rounds. A later selection avoids the earlier reservations.

The batches are determined by the exchanges. They can be singletons. The result puts the low multiplier, the base omissions and actual compensating entrants in the same selection. It needs neither the multiplier in [AssignedBases](AssignedBases.md) nor a separate selection for each label as allowed in [WitnessBundles](WitnessBundles.md). The order comparison used below is with the original maximum-order graph.

## 1. Local optimality pays for every subcollection

Let $G$ be four-clique-free with safe cap $C$. Work with original bare edges and triangles throughout. Fix $q\ge1$ safe bases $T_j$, possibly overlapping. Use a set $I$ of labels outside their union. On each $T_j$ give each $i\in I$ a list of $k$ disjoint blockers. A blocker $B$ consists of one or two base points with $\{i\}\cup B$ an original conflict. Require privacy, meaning that no point of $B$ sees any other label. Thus different labels' lists use disjoint points even across bases. The same label may reuse points across bases.

For a veto $Y$, let $D\subseteq I-Y$ be the labels being rewarded. Suppose each $i\in D$ has at least $l$ blockers avoiding $Y$ on each base. Maximize
$$
                     |S|+h|S\cap D|                                \tag{1}
$$
over originally safe $S$ avoiding $Y$, with $h$ a positive integer. Put $A=S\cap D$. There is no requirement of intrinsic safety in $G-Y$.

On base $T_j$, for every $i\in A$ take $l$ intact blockers and pick one omitted point per blocker. This is possible since $i\in S$. Denote the set of picked points by $R_{ij}$. Make all choices before proceeding. For $B\subseteq A$ write $R=\bigcup_{i\in B}R_{ij}$. Consider **every** conflict in
$$
                          R\cup(S-I).
$$
It must meet $R$ and contain an entrant in $S-(T_j\cup I)$, since $R\subseteq T_j$ and both $S$ and $T_j$ are safe. Every transversal $W$ of these conflicts satisfies
$$
                         |W|\ge(l-1-h)|B|.                          \tag{2}
$$
Indeed $((S-B)\cup R)-W$ is safe. Retained labels cause no new conflicts by privacy. This candidate still avoids $Y$, gains $l|B|-|B|$ points before paying $W$, and loses only $h|B|$ in bonus, as $W$ contains no labels when restricted to the indicated domain. Compare with (1).

The cap-only comparison would subtract the full deficit $C-|S|$ even when testing one label. Formula (2) instead depends on the size of the tested subcollection. In particular taking $W$ to be all the entrants gives a simultaneous lower bound on their number.

**Why activity alone fails.** Take a three-leaf star with its centre labelled. Add two disjoint components, each with base $\{x_1,x_2,x_3,z\}$ and opposite shore $\{i,y_1,y_2,y_3\}$. Label $i$ and use the edges $ix_j,x_jy_j,y_jz$ for all three indices. These components are bipartite with perfect matchings, hence have rank four. Use the union of the two bases and the three leaves as a maximum of size eleven. All labels have three private blockers. Taking the opposite shores and the star centre gives size nine with three labels, strictly active at unit price. The star centre has no compensating entrant. Replacing it by the three leaves increases (1) by one. This control tests the local proof below first-failure order.

## 2. Complete records in one selection

A record for $(i,j)$ consists of one conflict $F$ in $(S-I)\cup\bigcup_{a\in A} R_{aj}$ meeting $R_{ij}$, together with the whole chosen blocker corresponding to **each** picked point of $F$ on this base. Its resources are all these vertices. There are at most five, since at least one point of $F$ is an entrant. Thus the record includes an actual path $i,x,y$ through its omitted point to an entrant and all vertices witnessing the two conflicts. A second picked point may belong to a different label. A blocker partner may be in $S$.

**Packing theorem.** If
$$
                         l-1-h\ge20qb,                              \tag{3}
$$
then every $(i,j)\in A\times\{1,\ldots,q\}$ simultaneously gets $b$ records, all resource sets pairwise disjoint. This holds for every initial choice of the omitted points and every maximizer in (1).

Give each pair $b$ slots, each offering all its records. Use [the alternating-list lemma](WitnessBundles.md#1-a-finite-disjointness-lemma) with set size five. For sets of smaller sizes the proof is unchanged, or pad each offer with fresh points and replace any padding hits by real members of the offer. Failure gives a nonempty collection of $u$ slots hit on all their offers by a common $Z$ with $|Z|\le10(u-1)$. On some base $j$ those slots represent a set $B$ of at least $u/(qb)$ distinct labels.

For this base and $B$, take $W$ consisting of $Z$ in the domain of (2) and each picked point in $R$ whose corresponding blocker meets $Z$. Within this base the blockers are disjoint, so $|W|\le2|Z|$. Every mixed conflict in (2) supplies an offer for a covered slot, since it meets at least one of these labels' picked sets. If the conflict itself missed $Z$, one of its added blockers was hit. Thus $W$ is a transversal. This contradicts (2) and (3).

In particular an arbitrary pool of possible entrants is tested jointly. If we restrict (1) to $S\subseteq T_j\cup I\cup E$ for a single base, equivalently veto the rest, (2) still holds there. More generally this works on several bases provided the available lists survive the veto. The proof restores actual points of the prescribed bases. A potential entrant that cannot coexist with the other required entrants cannot contribute to this packing.

## 3. Forcing the maximizer by order

Now take $n=L(C)$, the maximum order at cap $C$. If
$$
                             h|D|>|Y|,                              \tag{4}
$$
the maximum in (1) exceeds $C$. Otherwise delete $Y$ and give each label in $D$ another $h$ independent twins, expanding old adjacencies completely. Every output-safe set projects to an originally safe set avoiding $Y$. Original bare edges remain bare on retained fibres and triangles lift. The output is four-clique-free and would gain order at cap $C$. This argument explains why the optimization can use the original conflicts even though deletion can create more bare pairs.

Here is a precise simultaneous coverage guarantee. Put $m=|I|$, $l=\lceil k/2\rceil$ and suppose (3) holds for $b=b_*$, with $1\le b_0\le b_*$. Begin with no veto. Keep vetoed all previously served labels and the resources of $b_0$ reserved records per served label per base. Also veto any pending label with fewer than $l$ intact blockers on some base. Label deletions do not affect the lists. Reward all remaining labels $D$.

While (4) holds take a maximizer of (1). Its entire trace on $I$ is $A\subseteq D$ and
$$
                     0\le C-|S|<h|A|.
$$
It serves all of $A$ by Section 2, with $b_*$ records each per base. Reserve $b_0$ each and proceed. The reserved resources avoid the previous veto, so no point is reused. An unreserved record is asserted only inside its round.

At termination let $z$ count all served labels. At most $5qb_0z$ nonlabel resources have been reserved. Each damaged label has lost at least $k/2$ blockers on a single base. Different damaged labels require disjoint losses by privacy, so at most $10qb_0z/k$ are damaged. Consequently $|Y|\le (1+5qb_0+10qb_0/k)z$ and $|D|\ge m-(1+10qb_0/k)z$. Substitution in the stopping condition gives
$$
                z\ge \frac{hm}{(h+1)(1+10qb_0/k)+5qb_0}.           \tag{5}
$$
In particular at $h=b_0=1$ the witness for every round has unit activity with the full packing for that same batch. Formula (2) gives at least $(l-2)|A|$ distinct entrants on every base even if we reserve just one record per label. The entrants on different bases may coincide outside the packing.

## 4. The scale of the lists

Assume now $n=L(C)>M(C)$ at the least failing cap. Use any fixed $q$ prescribed original safe sets of deficit at most $C/\log C$. Write $g=\log C/\log\log C$. In a region of size at least $\eta n$, [the blocker lemma](AssignedBases.md#4-a-lower-bound-against-every-preselected-family) gives $\lfloor c g\rfloor$ disjoint blockers per label on every base simultaneously, after excluding the bases and at most $\eta n/2$ exceptional points. Apply it with allowance $\eta/(2q)$ and use $qC=o(n)$. This step uses the internal mixed-conflict bound.

To enforce privacy, sample these candidates independently with probability $\delta/C$. Conditioned on selecting a label, the probability of another selected neighbour is at most $\delta$ by neighbourhood safety. Each listed blocker sees another sampled label with probability at most $2\delta$. Thus the probability that half or more of a list is spoiled is at most $4\delta$ by expectation. Take $(1+4q)\delta<1/2$ and retain labels with no selected neighbour and fewer than half spoiled on every list. Some outcome retains $\Omega_{\eta,q}(n/C)$ labels. Trim to $m=\Theta_{\eta,q}(C/\log C)$ and $k=\Theta(g)$ private blockers per base. This uses [the Ramsey growth bounds](RankLoss.md#1-the-price-through-a-vertex).

At unit multiplier take $b_*=\lfloor(l-2)/(20q)\rfloor$ and $b_0=1$. This proves the assertions at the start. A different tradeoff takes $h=\lfloor k/8\rfloor$, $b_*=\lfloor k/(80q)\rfloor$ and $b_0=b_*$. Then (3) holds eventually, (5) still gives a positive fraction and $\Omega_{\eta,q}(C/\log\log C)$ complete records are globally disjoint. Deficits are $O(hm)=o(C)$ even there.

## 5. Scope

The gain test (4) forces a compatible selection while (2) forces its compensation. This result does not force any particular batch to be chosen. Even at unit price, each successive maximizer could hit just one label and have deficit zero. In that regime the theorem supplies many different actual maxima with disjoint reservations. It does not yet exclude such a family at Ramsey order.

[Checks](batch_compensation.py) test the local optimality inequality, whole records, the deficit distinction and successive payments. The general proofs are on paper.
