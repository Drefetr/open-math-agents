# Individual order-26 floor and triangle rank

Let Q be an edge-minimal obstruction to a red/blue edge colouring with
no monochromatic triangle. Suppose Q is K₄-free of maximum degree 13 or
less, with 26 vertices after dropping isolates. Write M and T for its edge
and triangle counts, h = E_Q = 2M − 208 and g = T − M. No condition on
H, the exterior or other witnesses is needed here.

Every link is triangle-free and every cut of it leaves at least two
uncut edges. Otherwise colour after deleting the root and give opposite
colours to the spokes of the two parts, choosing the orientation to
avoid a monochromatic triangle on the possible uncut edge. Thus the
[seven-vertex cut lemma](../Sender.md) gives minimum degree eight.
Each edge has at least two common neighbours since a good colouring
after its deletion must block both colours on restoration.

## Strictness through 118 edges

The triangle-by-edge matrix has full column rank for all independently
positive incidence weights. A nonzero kernel vector signs its support
with both signs in each touched triangle. Colour the remaining proper
subgraph and use the signs to finish. Thus g ≥ 0.

Suppose g = 0. Use the bijection of edges to containing triangles and
the star, switch, drop and gain arguments of
[Rank, proof of the strictness test](../../active_contacts/Rank.md).
Choose a bijection minimising the number s of two-cycle stars.
Let b count edges on cycles at both ends, Z those on neither and J
the doubles permitting a switch. There are 5(26+s)+ℓ cycle positions
with ℓ ≥ 0, so

    b = 26 − h/2 + 5s + ℓ + Z.

Among one-cycle stars let m count degrees at least nine and G sum the
positive parts of degree minus nine. Then m+G ≤ h−2s and G ≤ 4m.
The two-cycle stars have at most 10s+ℓ cycle positions. In the charging
proof of (3) in Rank, every charge to a two-cycle star lands on an
original cycle position, as in [Local](../round3/Local.md). A drop is
on a double, and the opposite star charged after a switch is unchanged.
Let w count one-cycle stars receiving two charges. This needs degree 13.
There are no third charges or charges at eights. Thus

    3b − 2(b−J) − 2Z ≤ m + w + 10s + ℓ.

We can also debit w in the gain bound (2) of Rank. A gain requires an
off-cycle position whose original subtree has at least five positions,
and each such position can account for at most one gain. At degree 13
the usual bound is four. With two original marks there are two groups
of four feeding a five-cycle, so there is no gain. The only other way
to receive two charges is the exceptional interior charge after a switch
at this very star. The old and new cycles share just the switching
position y. The new cycle has marks at y and an interior position u, so
both cycles have length five. Four positions outside their union feed
into u after switching. They must reach u before any other new cycle
position, and the original successors differ only at y. In the original
tree the path to y from the new successor of y is

    k → p → r → t → y,    u in {p,r}.

A subtree of at least five off-cycle positions must contain u. The four
additional positions all feed into u, and the portion strictly below u
on the displayed path has at most two positions. Thus at most three
roots qualify, among u and its ancestors before y. This saves at least
one gain for every star counted by w. The b−J distinct drops in Rank
also use distinct two-cycle positions. Minimality of s gives

    b−J ≤ min(G−w, 10s+ℓ).

Substitution and cancellation of 2ℓ give

    3(26−h/2) + 5s ≤ m+w + 2 min(G−w,10s)
                    ≤ m+G + min(G,10s).

For h ≤ 28 the left side is at least 36+5s. At s = 0,1 the right side
is at most 28+8s. At s ≥ 2 it is at most 9(28−2s)/5 ≤ 216/5.
Both cases contradict the inequality. Hence **T ≥ M+1 for M ≤ 118**.
With maximum degree twelve one can simply set w = 0 throughout.

## Starting floor and prices

Use the computer-assisted local bounds in
[TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md).
At degree d with t link edges start with 488+1680(d−8)−104t, add
incident mixed prices at eights and subtract them otherwise. The
resulting nonnegative slacks sum to 1524h−19760−312g by cancellation
and Σt = 3T. Thus h ≥ 14 by parity. At h = 14 the ceiling is 1264,
but the order-26 row of [No14](../../simultaneous_selection/transition/No14.md)
gives a lower bound 221·26−320·14 = 1266. Consequently **M ≥ 112**.
For M = 112 through 118 the respective slack ceilings are 4312, 7360,
10408, 13456, 16504, 19552 and 22600. Each further unit of g costs 312.

The rank argument is mathematical. The starting floor imports the
historical enumerations in TenPrice and No14. No new Lean proof is
claimed. These bounds apply to Q on its own edge set. On a critical
union of order 26 a spanning Q has h ≤ E by inclusion, with equality
only when Q is the entire union.
