# The third position and reversals with a single gain

**H39-E125.** In the reduced H=39 host every edge-minimal noncolourable
marked witness on 27 nonisolated vertices has at least **126 edges**.
This is conditional on the earlier computer-assisted inputs. The new
argument is mathematical and outside Lean. Run `python3 Cycle.py` here
to check its finite arithmetic.

## Inputs and scope

The host is K₄-free of order 67, has maximum degree 13, has no safe
fourteen and has 39 vertices with at least six bare edges each.
The witness Q is edge-minimal for having no red/blue colouring avoiding
monochromatic triangles. All edges, degrees, links and triangles in the
argument below are in **Q**. No assumption about the size of the union
or the rest of the induced graph enters the proof.

Use the comparison revision `1a9cb153674c52b2dcffd1f548fa3be8e15a7915`
with paths relative to `order67_unified_interval` for the following inputs.

* `critical_transfer/round13` through `round15` give the order floor 27
  and size floor 125 at order 27. Their embedded hypotheses allow 33
  through 43 highs. In particular the exterior of a 27-vertex witness
  here contains at most one low and any marked colouring needed there
  uses inherited markings.
* Suppose Q has 125 edges. The individual calculations in
  `critical_transfer/round17/README.md`, including the strict prices,
  give exactly 125 triangles, degrees 8 through 11 and one of eight
  populations in `Populations.csv`. These calculations concern Q, even
  when Q omits an active vertex. The H=40 induced-edge argument in that
  file is not used. The proof here only needs that the number of eights
  is between six and nine inclusive, besides the degree range and
  triangle equality.
* We use the star facts of `active_contacts/Rank.md` and the refinement
  counting only cycle positions at two-cycle stars in
  `critical_transfer/round5/Rank26.md`. These local matching arguments
  apply to any K₄-free edge-minimal witness with triangle equality and
  the given degree bounds. We detail their use below. The checker
  imports the eight populations, with optional validation against the
  pinned CSV. It does not reprove the earlier inputs.

## Bijections and charges

At equality assign the edges bijectively to incident triangles, using
the nonsingular triangle-by-edge matrix. For each vertex x put an arc
y → i in its link when xy is assigned xyi. Each position has one
successor. Every directed cycle has odd length at least five. Indeed an
even cycle would allow alternating signs on its spokes, propagated
backwards to every edge whose assigned triangle touches a signed edge.
Every touched triangle would receive both signs, permitting a good
colouring by criticality. Two-cycles violate bijectivity and triangles
in the link violate K₄-freeness.

Choose a bijection minimizing the number s of stars with two cycles.
They each have just two pentagons by the degree bound. Let L be total
cycle length in excess of 5(27+s), b the number of edges on cycles at
both ends (doubles), and Z the number on neither. Thus

    b = 10 + 5s + L + Z.

A reversal reassigns the triangles around one directed cycle to the
next spokes on that cycle. The reversing star retains its cycle sets.
Only stars at positions on that cycle can otherwise change, each at
the single position corresponding to the reversing centre.

Recall the double lemma from Rank. At a double xy, reversing at one
end can either switch the cycle through the other end's corresponding
position to one meeting it only there, or drop a cycle at a two-cycle
star. To see the alternatives, write i for the common successor and
j,k for the cycle predecessors at x,y respectively. They are distinct
by bijectivity. Delete y at x, and x at y, obtaining at each end a
main tree from the broken cycle with its attached branches. If k
and j both lie in the respective main trees at x and y, all three of
i,j,k lie in both. Reassign the triangles xyi, xyj, xyk to xy, one
spoke at x and one at y in any order, orienting both trees towards
the chosen spokes and using their tree triangles on all other
positions. Choosing two equal-parity positions in the tree at x for
xy and the x-spoke makes an even cycle. Thus, up to exchanging ends,
k lies outside the main tree at x. Reversing at y now sends y to k
at x. This joins another unicyclic component (drop) or closes a
branch formerly feeding first into y (switch).

Let r count doubles permitting no switch. Charge one drop for each of
these and one switch for every other double. A switch needs a mark,
a cycle position into which at least four off-cycle positions feed
first. One-cycle stars have at most one mark and it persists at the
switching position after a switch. Two-cycle stars cannot switch.
The r drops are charged to distinct cycle positions in two-cycle stars,
so r ≤ 10s.

Let m count one-cycle stars of degree at least nine. Let G sum d−9 on
these m stars. Across *all individual reversals from this bijection*
there are at most G gains of a second cycle. A gain changes an
off-cycle position whose subtree contains at least five positions,
including itself. At most six positions are off-cycle, so qualifying
subtrees are nested and have distinct sizes from five to at most d−5.
Each qualifying position determines at most one initiating reversal.
By minimality of s every reversal gains at least as many cycles as
it drops. Consequently

    r ≤ min(10s,G),    m + G ≤ 34 − 2s.

## A third position at every pentagon reversal

For a chosen switch at x initiated by reversing at y write the old
path as k → p → … → q → t → y, allowing p → q directly. The new cycle
uses this path and y → k. The four displayed positions before y are
distinct and off-cycle at x originally. The stars at p and q are
unchanged, since they miss y by triangle-freeness of the link at x
(the shared neighbours there are k and t).

**If the reversing cycle at y is a pentagon, the star at t is also
unchanged.** In the link at y the position t is adjacent to x. It is
distinct from the two neighbours i,k of x on the reversing pentagon.
Indeed xyt was assigned to xt, whereas xyi and xyk were assigned to
xy and yk. Every pentagon in a triangle-free graph is induced, so t
cannot be on that pentagon.

For each unchanged star u among these three positions, unless xu was
off-cycle at both ends, xu is now double. Its double lemma forces a
mark or a two-cycle position at u, since x still has just one cycle
and its only possible mark is at y. Charge the original position x
at u. These charges are all distinct. Each switching centre can be
used just once by the single-mark bound, and a charged edge was
off-cycle at that centre originally, hence could not already have
been charged as a double. Omissions due to edges off-cycle at both
ends cost at most 2Z directed incidences.

A reversing cycle of length l ≥ 7 can account for at most l omitted
third charges, one per position, and l ≤ 7(l−5)/2. Thus the total
exception cost is at most 7L/2. Counting the original b charges and
the extra charges against all available slots gives

    4b − 3r − 2Z − 7L/2 ≤ m + 10s,
    40 + 10s + L/2 + 2Z ≤ m + 3r.                         (1)

Write h for the number of eights. At s=0, r=0 contradicts (1). At
s≥2 use m=27−h−s ≥ 18−s and r ≤ 34−2s−m. The right side is at most
66−4s, less than 40+10s. At s=1, m ≤ 20 and r ≤ 10, forcing

    m=20, h=6, r=10, L=Z=0, b=15, G≤12.

Only population 51 reaches this step. Crucially, these conclusions
hold for **every minimizing bijection** on Q.

## A reversal with a single gain

Let x be the unique two-cycle centre. Its ten cycle positions must
all be doubles permitting no switch, since all ten drops need distinct
positions there. At the ten opposite centres y this gives ten distinct
reversals each dropping the cycle at x that contains y. Each reversal
gains at least once. As there are at most twelve gains over all
reversals, at least eight of these ten have exactly one gain.

Take any such reversal and call the gaining centre z. The resulting
bijection is still minimizing with one two-cycle centre, now z. Thus
all ten cycle positions there are double. Its **old** pentagon
persists because a gain changes only the successor at y, which was
off-cycle there. In particular y is absent from this old pentagon. The
reversing pentagon at y contains x and z. At most two positions of
the old pentagon at z can lie on the reversing pentagon, as all are
adjacent to z and the reversing pentagon is induced in the link at y.
At least three positions u are therefore outside it. In particular
u differs from x, and the star at u did not change. Each zu was
already double in the original bijection, with both endpoints
originally one-cycle stars.

A star can gain at most twice over the individual reversals by the
subtree bound. Thus the eight single-gain reversals need at least
four distinct gaining centres. These require at least twelve original
incidences of doubles between one-cycle stars. There are only
15−10=5 such edges and ten incidences. This contradiction proves
H39-E125.

On support 27 any witness now costs at least 126 union edges. On
support 28 a witness omitting one active costs at least 126+8=134
union edges, by the omitted active's minimum union degree. Every
H=39 record in the pinned projection has U≤133 at support 28.
Consequently all remaining witnesses there must span and j=2 is
impossible, including under inherited markings.

## A transferable strict triangle bound for spanning witnesses

**H39-T128.** Suppose an individual K₄-free, edge-minimal noncolourable
witness has order 28, degrees 8 through 13, and M ≤ 128 edges. Then it
has at least M+1 triangles. This conclusion concerns the witness's own
triangles and does not by itself exclude any record.

By rank, it suffices to rule out triangle equality. Apply the same
minimizing assignment. Write eQ = 2M−224 ≤ 32 and let B be the part
of L occurring at two-cycle stars. Then 0 ≤ B ≤ 2s because cycles
are odd, and b = 140−M + 5s + L + Z. The two-cycle stars have 10s+B
cycle positions. Therefore

    m + G ≤ eQ − 2s − B,      G ≤ 4m.

For clarity we detail the degree-thirteen correction of Rank26 with
the extra third charge. A switch still needs a one-cycle star since
two disjoint cycles and four further positions would require 14.
A one-cycle star has at most two marks. Distinct switches at one
star use disjoint paths of off-cycle positions, as they feed first
into different marks. If after a switch an extra charge (at p, q
or t with unchanged opposite star) cannot be paid at the opposite
end, its own switching star must now have another mark at this
position, besides the persistent mark. Pay this charge there.

Such a second mark requires degree 13. The new cycle has length five
and there must be four positions feeding each mark. Since the old
cycle minus the switching position feeds into that position, it too
had length five and no other original mark was possible. Thus at
most one exceptional charge occurs at this star, on top of just one
original charge. In all cases a one-cycle star gets at most two
charges. Let w count those getting two. Each of the w loses at least
one unit from its gain bound of four.

* Two original marks have separate groups of four positions, so no
  off-cycle subtree has size at least five.
* With an exceptional charge the old off-cycle positions are the
  path k → p → q → t → y (excluding y) and four extra positions
  feeding first into the exceptional position on the new cycle.
  The latter positions already reach that position before y in
  the old star because only the successor at y changes. Each has
  subtree size at most four, and k has size one. Thus at most
  p, q and t could generate a gain. This covers t as well.

The slot and gain bounds become

    4b − 3r − 2Z − 7L/2 ≤ m + w + 10s + B,
    r ≤ min(10s+B, G−w).

Substitute b and use L ≥ B to get

    112 − 2eQ + 10s ≤ m + w + 3r + B/2
                    ≤ eQ − 2s − B/2 + 2r.

Consequently, writing P = 32−2s−B,

    16 + 12s + B/2 ≤ 2r ≤ min(20s+2B, 8P/5).

For s ≤ 1 this fails as B ≤ 2s. For s ≥ 3 the left side is at
least 52 and the right side at most 208/5. At s=2, B ≥ 2 would
require r ≥ 21 but r ≤ 104/5. Thus B=0, r=20, with equality in
the lower-bound derivation. In particular

    eQ=32, m+w=8, r=G−w, m+G=eQ−2s.

The last equality forces both two-cycle centres to have degree ten
in **every minimizing assignment**. Since r=G−w, the total number
of gains over all single reversals equals that of drops. Each
reversal thus gains exactly as often as it drops, and every
resulting assignment still minimizes s. Every gain must therefore
occur at a vertex of degree ten. Each such one-cycle vertex can
gain at most once, so the total number of gains is at most m ≤ 8,
contradicting r=20. This proves H39-T128, with no further exterior
hypothesis.
