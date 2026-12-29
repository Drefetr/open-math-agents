# Which indices work under arbitrary bijections?

Use $G_i$ for the predecessor test and $E_i$ for the test allowing nonauxiliary targets in [§3](README.md). Think of these sets first as sets of private points. For either test the minimum common size over independent enumerations of the two layers is
$$
 \max(0, |S_0|+|S_1|-b).
$$
Indeed place as much of the second set outside the first as possible. This separates changing a bijection from changing the assigned maxima themselves.

For one layer, $G=\varnothing$ holds exactly when the indices split into isolated $k$-sets and every point is assigned its entire block. A sink strongly connected component contains all outgoing neighbours of each member, hence has size at least $k$. All its members and all outside predecessors reach every member. If $G$ is empty these predecessors fit in a single assigned $k$-set, so the component has size $k$ with no incoming arcs. Every index reaches a sink. The converse is immediate. Thus $k\nmid b$ guarantees some good point per layer but gives no intersection by itself. With $Z_*\ne\varnothing$, $E$ always contains $D$, even in the partition case.

## 1. Walk switches

Use [Walk §1](../36-synthesis/Walk.md) with [31 §§2–4](https://github.com/Drefetr/open-math-agents/blob/dc80d1ed5bb5b98754b7bc2f761c1c1ae2338500/RamseyRelative/Parallel/31-exchange/README.md). **Every switch point belongs to $G$ for every allowable covering map.** In one core fix a switch coordinate and either bit. Choose two distinct proper patterns with this bit, possible since the selector has at least three coordinates. Each pattern has a nonempty pattern set. A maximum containing any of its points must use the full shores of precisely this pattern, by the switch sizes, the nonswitch bound and the pattern incidences. This applies per component since the layer cap is additive. Thus a chosen point of each pattern set points to every point on the specified shore. No maximum contains both pattern points, as they prescribe opposite shores at another coordinate. The assigned top of any point on the specified shore therefore omits at least one predecessor.

All switch points together are a strict majority by the oversized shores. Hence even the test $G$ always has a common index in Walk, with no need to match layers or consult the default.

## 2. The published 32 construction

Distinguish the two levels of [32, README §§2–4](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/README.md) and [TwoEdits §§1–4](https://github.com/Drefetr/open-math-agents/blob/8de4ff9b1aa96d8dc808a4f2515e2a114f3a4088/RamseyRelative/Parallel/32-triple/TwoEdits.md). Inside **one** outer private layer let $V_0,V_1$ be the inner classes of size $n$, $W_0,W_1$ the two block systems of size $105d$ each, $M_i$ their default $45d$-sets in classes $2,4,6$, and $Z'$ the $n$ inner targets. Write $v_{i,t}$ for a class point and $z'_t$ for a target. There are no inner free labels. Thus
$$
 k=n+45d,\qquad b=3n+210d=3k+75d.
$$
There are $210d$ auxiliary labels inside. If $n_0$ counts the targets before the inner root padding, the pre-padding order is $h=211d+3n_0$. Write $r=10hd$ for the number of padding labels, so $n=n_0+r$, $r>210d+3n_0$, $n>630d$, and $2r>b/2$.

**Published covers.** Every inner class point of $V_i$ occurs in all $n$ tops assigned to $V_i$ and all $105d$ assigned to $W_i$. These are $n+105d>k$ direct predecessors. Thus $|G|\ge2n>b/2$. Every two bijections work.

**Arbitrary outer covering map, fixed published default and inner graph.** Here $D=V_0\cup M_0$. In this paragraph $Z_*\ne\varnothing$. We have $|E|\ge n+(n-210d)>b/2$.

To see this, every private top containing a point of $W_1$ uses just $V_1$ among the two inner classes. Both or neither gives strict slack by $105d>45d+2$. With only $V_0$, equality in the inner label count forces the selected $W_1$ set to contain the predecessors of all its points. Indeed an outside index pointing into it would lose both labels of its auxiliary edge with at most one target charge. The published assignment at class $c$ takes all of classes $c,c+2,c+4$ in its block. Following predecessors by steps of $-2$ would put every class of that block in an independent set, which is impossible.

Thus for each nonauxiliary inner label $t$, every assigned top of a point of $W_1$ contains $v_{1,t}$ or $z'_t$. These are the only ways to pay that label in a tight count. If both points were outside $G$, the two sets of their direct predecessors would be independent, being contained in their respective assigned tops. They cannot cover $W_1$, which contains a seven-cycle even using nonrepresentatives. Consequently each such pair supplies a point of $G$. All of $V_0$ lies in $E$ by the default. This proves the claimed strict majority.

**Arbitrary covers can destroy the raw majority.** In the published private graph modify every assigned top as follows. In the one represented inner class replace all root-padding class points by the corresponding targets, except for the point being covered if it is such a class point. If a padding target already occurs, its class point was already absent. Padding targets see just their own root and their own class contacts, so this preserves host independence, size and coverage. Each of the $2r$ padding class points now occurs only in its own top, with singleton predecessor closure. All are outside $G$. Independent reindexing can therefore make the two $G$ sets disjoint even with the published default.

If the outer default may also be chosen, perform the same substitutions in $V_0\cup M_0$ without exception. This default still consists entirely of vertices in no host triangle. Now all $2r$ points are outside **$E$** as well. Reindex to make the two $E$ sets disjoint. This is an exception on precisely the published inner graphs with admissible new prescriptions. The obstruction is to the fixed independent rows. Both [§2 repairs](README.md) still apply at $g=2$. Even at $g=0$ the one-rung erasure per copy of TwoEdits §4 works, since the inner rank loss is unchanged and the outer charge uses only coverage.

**If the inner maps may change too**, even keeping $D=V_0\cup M_0$ does not force the $E$ majority. In $W_1$ assign $M_1$ to its own members. For a class-0 point use $0,2,4$ in its block, and for a point in $1,3,5$ use $1,3,5$ there. Use $2,4,6$ elsewhere. These full triples are host-independent across blocks because only one block can use a track endpoint. A nondefault point of $W_1$ now has an inner predecessor closure $A$ equal to class 0 alone or the three classes $1,3,5$ in its block. Both are independent and miss $M_1$.

For each such point use an outer covering top formed from $V_0\cup M_0$ by dropping both class labels of every inner auxiliary edge indexed in $A$, inserting one end target per such edge and all of $A$. The retained prescriptions miss $A$ by closure and default avoidance. The auxiliary targets see no block points. This exchanges $2|A|$ for $2|A|$. Assign $V_1\cup M_1$ on itself. Assign to every padding target the set $V_0\cup M_0$ with all padding class points replaced by their targets. Use the published choices on $V_0,W_0$ and nonpadding targets, with the actual inner prescriptions. For a padding label $t$, the predecessors of $v_{1,t}$ are exactly $V_1\cup M_1$, those of $z'_t$ exactly the padding targets. Each closure lies in its own assigned top and misses $D$. This again gives $2r$ points outside $E$.

All these changes preserve the inner cap argument, the blockage proof and the rung repair. In particular the intact blocks used for inner blockage have not changed. Only inner class contacts to host-independent block maxima at auxiliary labels were changed in the last variant. The defaults used for score padding remain outside triangles. In the two-level host all modified nondefault contacts are counted before the relevant final padding. Hence the live route proof of 32 still applies. Its seed and prism construction does **not** assert the ten-clause links of 31.

## 3. A divisible example with the full links of 31

Start with Walk at $d=3,g=2$ and original private parameters $b_0,k_0$ with $b_0<3k_0$, as ensured by the oversized switches. Before adding the outer classes, independently augment each private layer by the same disjoint bare factors with no core contacts. We give elementary descriptions so the example requires no graph catalogue.

* Use $j=3k_0-b_0+1$ copies of the graph on even subsets of $[5]$ joined at symmetric difference size four. It is triangle-free of degree five since distinct four-sets differ in two positions. Translating an independent set through one of its members gives the empty set and pairwise intersecting two-sets. There are at most four of the latter, since they form a star or are contained in a triangle. Its rank is five, attained by any open neighbourhood.
* Use one graph on $3a-1$ cyclic positions, adjacent at cyclic distance at least $a$, with $a\ge b_0+16j+1$. A triangle would need three cyclic gaps at least $a$. The degree is $a$. In an independent set containing 0, the furthest occupied positions to left and right have distances at most $a-1$ each. Their sum is at most $2a-2$, so the complementary gap exceeds $a$. Independence forces the sum to be at most $a-1$, with the one-sided case immediate. Hence the rank is $a$, attained by $a$ consecutive positions.

In either graph every independent row misses a maximum, the open neighbourhood of any member for a nonempty row. Every point belongs to a maximum. Addition of ranks and products of disjoint responses prove the private hypotheses, including the responses after core changes used in Walk §3. The new parameters satisfy
$$
 b=b_0+16j+3a-1=3(k_0+5j+a)=3k.
$$

On the cyclic factor take consecutive blocks $D,B,H'$ of sizes $a,a,a-1$ in that order, using $D$ as default. Assign $D$ to its members, $B$ to its members and $H'$ together with the first point of $D$ to every member of $H'$. For each product cover use the assigned top on the component of the covered point and defaults elsewhere. The closures on $B,H'$ are the respective blocks, both contained in the assigned tops and disjoint from the default. Thus $2a-1\ge b/2$ points per layer are outside $E$. Choosing the two bijections so the $E$ sets are disjoint defeats **all** cross choices of [§3](README.md). Omitting the $j$ factors and taking $a$ large gives the same failure with $2k<b<3k$.

The new edges outside the marked cores are bare. Take the root padding count after building the augmented layers and outer classes. The live, stopping and link checks in [Shared §1](Shared.md) apply verbatim to these three intact cores. The one-edit lower bound of Walk §3 is unchanged, and the switch erasures of Walk §4 still work by adding the untouched ranks. In particular the restricted failure at $b=3k$ coexists with the sharp two-edit **success** for gain three. No observation about just one matching or row is used as a lower bound for unrestricted edits.
