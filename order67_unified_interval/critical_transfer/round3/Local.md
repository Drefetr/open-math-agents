# Three local bounds for a 25-vertex witness

Work in an edge-minimal noncolourable marked graph Q under the host assumptions
of [RoundTwo](../RoundTwo.md). Write C for its 25 vertices, M for its edge
count, T for its triangle count and E_Q = 2M−200 for its own degree excess.
Only the first result uses the exterior. The colouring arguments in the last
two sections apply to arbitrary K₄-free graphs.

## Strict triangle rank through 114 edges

The inherited marked graph outside C admits a good colouring since it has at
most nine original lows for H ≥ 33. Use [Coverage](../../inactive_recurrence/Coverage.md)
with the whole exterior. For a safe d-set inside C the lower bounds for
exterior contacts clipped at two are 26, 32, 38, 45, 56, 71 in order for
d = 8 through 13. These are the values of
`floors(25, 1, 0)` in [the Hall checker](../../hall/Order67HallStreams.py).
A Q-neighbourhood is safe. A member of Q-degree p has at most 13−p
exterior contacts. Thus the sum of Q-degree excesses over neighbours is
at most 14, 13, 12, 10, 4, −6 in the same order. In particular Δ(Q) ≤ 12.
The same bounds hold with degrees in the ambient graph induced on C.

**Claim.** For M ≤ 114 we have T ≥ M+1. Use the assignment and switch proof
of [Strict25](../../simultaneous_selection/transition/Strict25.md) up to its
last counting inequality. Suppose T=M. Use s for the number of two-cycle
stars in the minimum assignment, b for the number of double edges, Z for
edges on neither cycle and J for doubles permitting a switch. Let m count
single stars of degree ≥ 9, and G sum the positive parts of degree minus
nine on single stars. Since Δ ≤ 12 no star needs two marks.

Let ℓ count the cycle positions in excess of 5(25+s). We have

    b = 125 + 5s + ℓ − M + Z.
    b−J ≤ min(G, 10s + ℓ).
    3b−2(b−J)−2Z ≤ m + 10s + ℓ.

Indeed the charges to two-cycle stars in the cited argument all land on
**cycle positions**. A drop is charged on an original double. A charge
after a switch at another vertex lands on a position then on a cycle in
an unchanged star, hence originally on a cycle. There are at most 10s+ℓ
such positions. The other charges land on distinct original marks.

Consequently 33+5s+2ℓ+Z ≤ m+2 min(G,10s+ℓ), so
33+5s ≤ m+2 min(G,10s). But m+G ≤ E_Q−2s ≤ 28−2s. At s ≤ 1 the right
side is at most 28+8s, too small. At s ≥ 2 use G ≤ 3m. The right side
is at most 7(m+G)/4 ≤ 7(28−2s)/4, also too small.

## Prescribed path through order 18

The two edges of any induced path abc can be given the same prescribed
colour through order 18, **even if a K₃,₃,₃ occurs**. Use [Path18](../Path18.md)
and its two checks, along with [Path17](../Path17.md). The initial pivot
sees a and misses b. The only residual skipped in the nine-position
enumeration is equality in the K₄-free Turán bound. Thus R = K₃,₃,₃.

Choose u in the same part of R as b, different from b. It misses b and
is outside the path, since both endpoints see b. Its link contains K₃,₃,
so in the minimal failure it has degree at least nine by the cut argument
in Path18. Pivot instead at u. There are now at most eight residual
vertices. If u sees either endpoint use Path17. Otherwise the path is
entirely residual and `inside8.cpp` applies. This avoids having only the
middle vertex in the pivot neighbourhood. Thus after removing the root
of a 25-vertex witness, any such failed prescription omits at most five
more vertices.

## Ten positions outside an all-blue set

**Claim.** In a K₄-free graph partitioned into a triangle-free set X of
size at most 13 and a set W of size at most ten, colouring all X edges
blue always extends to a good colouring.

Pad W by isolates to size ten. Apply the orientation census in
[the 46-high proof, Section 3](../../../order67_exclude46/Order67Exclude46.md)
and the pivot-free head construction of [TenPrecolour](../TenPrecolour.md).
The two exceptional types are treated below without any restrictions on
degrees or on copies of K₃,₃,₃ in the host.

First choose a good colouring on W. Call each vertex of X a row. Start
all crossing edges red. At each row choose some W neighbours for blue
crossing edges. Three conditions suffice.

1. The chosen positions meet every red edge among that row's neighbours.
2. No blue edge joins two chosen positions of a row.
3. Adjacent rows have disjoint choices.

The first two conditions check triangles meeting X once. The third checks
triangles meeting X twice.

### A rule for choosing a side

Suppose the red edges under consideration run between two independent
classes. At every row seeing such an edge, choose one side and take all
endpoints on that side of these red edges in the row. At every adjacent
pair of such rows, a side with a common endpoint forbids choosing that
side at both rows. If the classes are completely joined, at most one
side can be forbidden this way, since a common endpoint on both sides
would give a K₄.

This choice works on any group of at most seven rows if each adjacency
forbids at most one side. Indeed the induced triangle-free graph admits
a bipartition with at most one uncut edge by the seven-vertex cut lemma
used in [Sender](../Sender.md). Choose opposite sides on the two parts,
orienting the uncut edge away from its forbidden side.

If some adjacencies can forbid both sides, call their endpoints exceptional.
Up to four rows always work by bipartiteness. With five rows it suffices
that at most four are exceptional, and with six that at most three are
exceptional. To see this, a nonbipartite graph in these cases contains
an induced five-cycle. The possible sixth vertex sees at most two
nonconsecutive cycle positions. With at most one such neighbour, any
cycle edge can be left as the sole uncut edge. With two, the length-three
path between them along the cycle has four vertices. Any edge on that
path can be left as the sole uncut edge, putting the sixth vertex on
the same side as the intermediate position of the shorter path.
In each case some eligible edge has a nonexceptional endpoint.

### W contains K₃,₃,₃

Call the base classes A, B, C and the remaining position z. There are
no edges within a base class, and z misses a whole class, say C. Thus
A, B, C′ = C ∪ {z} are independent. Colour the edges between any one
pair of classes red and all other W edges blue. This is good, and the
side rule above suffices.

Let the AB rows be those seeing an AB edge. If there are at most seven,
choose AB. Otherwise there are at most five rows outside AB. The AC′
and BC′ groups are disjoint. A row in both would see A and B, so cannot
see C, and would see z and two adjacent neighbours of z, impossible.
Call a row of either group regular if it sees C. The regular rows are
outside AB and hence total at most five.

An adjacency forbidding both sides in either group requires two regular
rows. Indeed, if a row misses C then every relevant red edge at that
row uses z. A shared endpoint on each side would give two shared
adjacent positions. Thus only regular rows need be counted as exceptional.
Also a group containing no regular rows works at any size by always
choosing the side opposite z, since every selected endpoint sees z.

If neither group works, each has at least five rows. A group of size
five needs five regular rows, leaving none for the other. Otherwise the
two sizes are 6 and 6 or 6 and 7. Size six needs at least four regular
rows. Size seven needs at least two, since with only one there is no
adjacency forbidding both choices. Every alternative contradicts the
limit of five regular rows.

### The subdivided-edge exception J

Write A for the independent triple joined to a K₃,₃ on B,C with the
edge bc subdivided by z, where b belongs to B and c to C. Count rows
seeing an edge of each of AB, AC, BC. The BC rows are disjoint from
both other groups by K₄-freeness.

If at most four rows see BC edges, colour BC and zA red, with all other
W edges blue. This is good since z has only the nonadjacent b,c as
neighbours outside A. Use the side rule for BC and choose the A endpoints
of any zA edges in each row. The latter rows cannot be BC rows, and
adjacent ones cannot share a selected position since both see z.

Otherwise at most eight rows can belong to AB or AC. Choose the smaller
group, say AB by symmetry. Colour AB, zb and zc red and all other W edges
blue. Every triangle in W uses both colours. If at most seven rows see
AB, use the side rule. If there are eight, both groups must consist of
the same eight rows. Each sees A and only b,c among B,C, since bc is
the only missing pair. Choose the A side throughout. Adjacent rows
cannot share a chosen position since both see b.

At rows seeing zb choose z, and at rows seeing zc choose c, doing both
when necessary. Neither kind of row sees A because z and b or c, together
with any A position, form a triangle. The two selected positions when
both occur are joined by a red edge. No two adjacent rows can share
either choice, since both would see the corresponding red edge. This
proves all three conditions and finishes the claim.

**Cascade consequence.** For a blue prescription on at most 12 positions
the complement in any minimal failure has at least eleven vertices. At
eleven, each must see an edge of X, or moving it into X gives a failed
prescription on at most 13 positions with ten outside. Thus there are
at least 22 contacts. The five-colour constructions in TenPrecolour then
require at least five positions and four edges in X.
