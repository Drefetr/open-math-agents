# Charging the neighbours of twelves when the maximum five is light

Use the application of [Seven.md](Seven.md) with Q≤56. In particular there are no thirteens. Put n=|P|, s=|B| and c=|C| for the nested populations of bare degrees at least 10, 11 and 12. We have c≤7 and X=n+s+c.

**If c≥3 then s+c≤33.** In particular at H=33 and H=34 the maximum five has weight at least 57. Indeed the [active bounds](../../active_contacts/summary.csv) give at least four and three vertices of bare degree at least twelve respectively, and X≥69 and X≥68. Both violate X≤H+33. At all high counts one can use

    Q≤56  ⇒  X≤max(2n+2,n+33).

For nonadjacent x,y in C, the union of their B-neighbourhoods has size at least s−7 by Seven. Each has degree twelve and they have a common neighbour in the host by diameter two. Thus s≤30 if c≥3. If C contains an independent triple then the union of the three B-neighbourhoods has size at least 3(s−7)−36, by adding the pair bounds and subtracting the degrees. It has size at most s−3, so s≤27.

For c≥4 with no independent triple, use the forest property in Seven. There is an edge xy and a third vertex z missing both endpoints. Indeed if there is an isolated vertex we are done, and otherwise there must be two disjoint edges or the graph is a star. A star has three independent leaves. For two disjoint edges at most one further edge among their ends is possible, giving the required triple. Since the neighbourhoods of x and y are disjoint,

    s ≥ |N_B(x) ∪ N_B(y) ∪ N_B(z)| ≥ 2(s−7)−12,

so s≤26. This proves the claim through c=6.

At c=7 take four independent twelves using bipartiteness. Every other vertex of B must see at least one of them. At most one has a specified singleton label, since two sharing that label are nonadjacent and could join the other three twelves. At most two have any specified double label, since three are mutually nonadjacent and could join the other two twelves. Hence

    48 ≥ 3(s−4) − 2·4 − 2·6,

giving s≤26 as required. In fact s≤25. If there are no singleton labels, drop the 2·4 deduction. Otherwise the three double labels containing an occupied singleton each have multiplicity at most one, by taking the singleton and the doubles together. This improves the right side by at least three.

## Applying the newer prices

The [simultaneous deletion table](../../active_contacts/Stability.md) gives X≥75,74,73 at H=33,34,35, respectively. Since n≤H the upper bound in the light case is at most 68,70,72 respectively. Thus Q≥57 throughout 33–35. At H=42, X≥78 implies that Q≤56 requires c≤2 and n≥38. Every bound in this note is on the reduced parameters.
