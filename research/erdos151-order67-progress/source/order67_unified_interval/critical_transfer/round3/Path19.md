# Prescribed paths in the 25-vertex cascade

Let Q be the witness of [Local](Local.md). Take an induced path abc
in the neighbourhood of v. In any induced subgraph of Q−v on at most
19 vertices containing the path, both edges can receive a common
prescribed colour in a good colouring. Consequently each such failed
prescription after deleting v omits **at most four additional vertices**.

## Finding a pivot

Suppose there is a smallest induced failure H containing the path.
By [Local](Local.md) its order is 19. Write W for the 16 vertices
outside the path. Every link of a member of W passes the cut test of
[RoundTwo](../RoundTwo.md) by restoring that vertex with the path
untouched. Every such vertex therefore has degree at least eight in H.

Suppose all 16 have degree eight. Use the local all-light diamond
exclusion on W. Here is why the imported argument applies to this
prescription. The eight-links have minimum degree two, since deleting
a position of degree zero or one would allow a seven-position cut to
extend. Thus they have the same seven possibilities by the eight-link
catalogue. Adjacent eights in W have codegree at most three. The maximum
four follows from the catalogue and the two-star restoration for four
in [the degree-eight proof](../../../Order67Generalisation14DegreeEightProof.lean)
uses the two link profiles and a fixed colouring away from those two
stars. Such a colouring is available by deleting either vertex, and
the path is outside both. Likewise the four-star restoration in
[the diamond proof](../../../Order67G11CoreDiamond.lean) takes these link
and codegree bounds and fixes a colouring away from all four vertices.
The centre and leaf assignments and their combination change only edges
incident to the four, preserving the prescription. Thus no edge in W
has two common neighbours in W.

In the link at any member of W the positions belonging to W now induce
maximum degree one. At least two positions must be on the path, since
otherwise seven positions need the sole remaining one as neighbour to
reach minimum degree two, impossible in an eight-link. This requires
32 contacts with the path. There are at most 3·11−4 = 29, since each
path vertex lost v from degree at most 12 and the two path edges
consume four incidences. Hence a pivot w in W of degree at least nine
exists.

## The nine-position test

Let S be the neighbourhood of w in H, and R the remaining at most nine
vertices besides w. Colour all w-spokes red and S blue, except for the
specific move below. Use the head rule of [Path17](../Path17.md).
A selected arc makes its edge red. An edge from R to S is blue exactly
when its R endpoint has a head adjacent to its S endpoint. Swapping all
colours at the end is allowed.

[Path19.cpp](Path19.cpp) pads R with isolates to nine and tests all
placements up to reversing the path. It uses the same degree sequences
and lexicographic symmetry reduction as [Path18](../Path18.md). It
checks the two colours and the conflict condition explicitly for every
successful orientation. The search for heads may be incomplete because
only successes are used. The unique labelling at 27 edges is treated
separately below. For every smaller edge count the tests are as follows.

* Wholly in S, any successful orientation suffices. Wholly in R, first
  try pointing both ends to b, then forbid both path edges as arcs.
* With just a in S use the directed case of Path18. For example if b
  points to c then both edges are red since c misses a. When this fails
  `directedCase` checks the other head choices for the triangle-free
  mask of a on R.
* With just b in S, try leaving both ends headless. Otherwise
  `endpoints` checks every triangle-free mask of b containing a,c
  against the successful head pairs, requiring both or neither head
  in that mask. An undefined head is counted as outside.
* With just b in R, try b headless or pointing to a target seeing
  both a,c or neither. As in Path18, if neither succeeds the possible
  targets partition into two independent sets. This leaves only the
  near-tripartite case below with b at the missing edge.
* With a,b in S and c in R, try c pointing to a neighbour of b.
  Otherwise enumerate every triangle-free row A of b on R containing c
  but no successful target. Try c headless and change bc to blue. There
  is no other blue crossing at c, so it suffices to check that no blue
  neighbour of c in A has its head in A. Retry also with a common
  neighbour pointing to c. Alternatively move b from S into R, apply
  the head construction to the enlarged R with b pointing to c or c
  pointing to b and b headless, and colour wb blue. Now both ab and bc
  are red and every triangle through wb has a different red spoke.
  The remaining cases have no common R neighbour of b,c. They are
  near-tripartite with c at the missing edge or the joined pair below.

## Exceptional residuals

In each exception S has size nine. Use the side rule of
[Local](Local.md), with S as the rows. Start crossings red and say
a row is active for a pair if it sees an edge of that pair.

**Near-tripartite.** R is a complete tripartite graph with parts A,B,C
of size three and one AC edge missing. The distinguished vertex b or c
is the C endpoint. If at most seven rows are active for AB, make AB
red and all other R edges blue. Apply the side rule for AB. When b is
in R both path edges are red. When c is in R change bc to blue. Row b
misses every neighbour of c, so in particular misses B and has no other
blue crossing. No other row has a blue crossing to c.

If at least eight rows are active for AB, at most one is active for AC,
since a row seeing an AC edge cannot see B. Make AC red and all other R
edges blue. When b is in R choose the A side throughout, keeping both
path edges red. When c is in R add b to the at most one AC row.
Choose the C side at b, including c even if its incident AC edge is
absent, and the A side at any other active row. Thus adjacent rows
have disjoint choices and all chosen positions within a row are
independent.

**Joined pair.** R is an independent pair containing c joined to a
triangle-free graph D on seven vertices. Row b sees only the pair. If
at most three rows see both sides of the join, colour the join red and
D blue. The mixed rows together with b are bipartite. Choose opposite
sides of the join in their two parts, with b choosing the pair. A mixed
row's D contacts are independent by K₄-freeness.

Otherwise at most four rows see an edge within D, since four or more
mixed rows cannot see such an edge and b sees none. Colour D red and
the join blue. Give bc blue. Orient the graph on the rows seeing D edges
with indegree at most one, possible as each triangle-free component of
order at most four is a tree or a four-cycle. At each such row choose
all its D contacts except those also seen by its incoming neighbour,
if any. The omitted set is independent since adjacent rows cannot
share an edge. Thus every red edge in the row is covered, and adjacent
rows choose disjoint sets.

**Complete tripartite.** At 27 edges R is K₃,₃,₃. Choose one class pair
red, the others blue. The three sets of active rows are disjoint.
When the path is wholly on one side, choose any pair with at most
four active rows and use the side rule. A path in R has its endpoints
in the same class. With just b on one side, the two R positions or
the single R position likewise occupy one class. Make the opposite
pair red if it has at most seven active rows. Otherwise some other
pair has no active rows, so make that pair red. Both crossings are red.

For a,b in S and c in R use the near-tripartite construction with c
in C. Row b cannot see an AB edge, and in the large AB case it can
be added to the at most one AC row. Choose opposite sides at adjacent
rows in this group with b choosing C, including c even if b is inactive.
Finally let just a lie in S, with b in B and c in C. If at most four
rows are active for BC, make BC red, using a bipartition of the active
rows so a chooses C when active. Otherwise at most four are active for
AC. Make AC red, use the side rule and colour ab blue. Row a sees b
so it cannot see an AC edge. No other row chooses b.

## Replay

Run with GCC and assertions enabled.

    g++ -O3 -std=c++17 Path19.cpp -o /tmp/path19
    /tmp/path19

The 507,453 labellings include one complete tripartite graph. On the
rest there are 4,567,068 headless trials, 15,514,972 directed trials,
4,567,068 adjacent placements, 10,510,786 placements with only the
middle in S, and 14,437,946 paths inside R. The checker routes 12 cases
to the near-tripartite argument and two to the joined-pair argument.
