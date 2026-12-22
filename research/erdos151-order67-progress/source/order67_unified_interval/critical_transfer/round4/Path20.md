# Prescribed paths by counting deleted edges

Take a single order-25 witness Q as in [Rank](Rank.md), of excess
E = 2|E(Q)|−200. Let P = abc be a path in the link of v. Its ends
are nonadjacent by K₄-freeness. Suppose no good colouring of Q−v
gives the two path edges the same prescribed colour. A good colouring
has no monochromatic triangle. The choice of common colour is immaterial
by a global colour swap.

Every induced failure H inside Q−v containing P satisfies the following
bounds. The omissions in the last column exclude v.

| E | Minimum order of H | Maximum further omissions |
|---:|---:|---:|
| 16 | 24 | 0 |
| 18 | 23 | 1 |
| 20 | 23 | 1 |
| 22 | 22 | 2 |

## The failure with the path fixed

Take H of minimum order, then take an edge-minimal subgraph K of H
containing the two path edges and still failing. Write W = V(H) ∖ P,
w = |W|, O = V(Q) ∖ V(H), k = |O|. In particular v belongs to O and
w = 22−k. Write M and T for the numbers of edges and triangles of K.
Put

    X = Σ over x in W of (d_K(x)−8),     F = e_K(W,P).

We have 2M = 8w+X+F+4. Also **T ≥ M−1**. In the triangle-by-edge matrix
identify the two path columns by adding them. A nonzero kernel vector
signs every touched triangle with both signs. If the path variable
vanishes, colour the zero edges with the prescription by minimality
of K, since some off-path edge was removed. If the path variable is
nonzero, the zero edges have a good colouring by restriction from Q−v,
using criticality of Q. In either case adjoining the signs and swapping
the two colours if needed would colour K, which proves full column rank.

For the local tests in K, call the degree-eight vertices of W light
and put every other position, **including all three of P**, in the
heavy class. Every edge incident to W has codegree at least two, since
deleting that edge gives a prescribed colouring and both choices of
colour must be blocked. Each link rooted in W passes the cut test by
restoring the root with P fixed. Thus degrees in W are at least eight
by [RoundTwo](../RoundTwo.md), and at most twelve by containment in Q.
A link at degree d has no independent set of size d−3. Otherwise the
complementary three positions give a cut with at most one uncut edge
or form a path. In the latter case every independent position sees at
most one side of the path bipartition, so it extends to the link.
In particular every codegree at this root is at most d−4.

Apply the mixed-price bounds of
[TenPrice](../../../order67_lower33/Order67Lower32/Order67Excess16/Order67Lower30/TenPrice.md)
at roots in W. We detail why these bounds transfer. Light-light
codegrees are at most three and there is no all-light diamond by the
two-star and four-star arguments of [Path19](../round3/Path19.md).
All the stars restored there lie in W. The eight-link catalogue applies
by the cut and minimum codegree tests. In the price proof the triangle
test restores the root and two light neighbours after deleting the
edge between them. The pair test takes a prescribed colouring after
deleting the root and changes only the two light stars. The endpoint
test restores the root and a light neighbour. Each starting colouring
exists by minimality, and all these operations leave the path edges
untouched. The heavy positions in the link need only be distinguished
from the tested light stars. No lower degree of such a position is
used. Thus the same local inequalities hold, including at degree ten
and the direct bounds at eleven and twelve.

Let tₓ count triangles at x in K. Summing the inequalities over W
cancels the internal mixed prices and gives

    104 Σ_W tₓ ≤ 488w + 1680X + Σ_{e between W and P} C(e),

where C(e) is the mixed price for a light W end and zero otherwise.
For each crossing edge e let p(e) be its codegree and r(e) its number
of common neighbours on P. Counting triangles with one or two vertices
on the path gives

    104 Σ_P tₓ = 52 Σ_{e between W and P} (p(e)+r(e)).

For a light W end, p ≤ 4 and the price table gives C ≤ 276−22r,
since every common path vertex is heavy in this marking. For a heavy
W end, p ≤ 8 and r ≤ 2. In both cases

    C + 52(p+r) ≤ 484 + 30r.

At a vertex of W with f path neighbours, they span at most 2f/3
path edges, so its crossing edges contribute at most 4f/3 to Σ r.
Consequently 312T ≤ 488w+1680X+524F. Substituting T ≥ M−1 yields

    760w + 312 ≤ 1524X + 368F.                              (1)

## The omitted vertices in Q

Now light and heavy refer to **degrees in Q**. In particular there is
no all-light diamond in Q. Let E_A denote the sum of Q-degrees minus
eight per vertex in a set A. Put

    R = e_Q(O)−E_O,     S = e_Q(O,P)−E_P.

In Q the cut from O to W has size 8k+E_O−2e_Q(O)−e_Q(O,P).
It is lost in K. The two path edges consume four incidences at P.
Hence

    X ≤ E−8k+2R+S,     F ≤ 20−S.                             (2)

The resulting upper bound on the right of (1) increases with both
R and S. We always have S ≤ 3k. If O contains a triangle, no vertex
of P sees the whole triangle. If O is all light and some vertex of O
has at least two neighbours in O, no light vertex in P sees all of O
by the diamond exclusion. In either case S ≤ 3(k−1).

By [Path19](../round3/Path19.md), k ≤ 5. The following cases bound R
and S together.

* **k = 5.** At most eight edges lie in O. Five light vertices span
  at most six, since in the presence of a triangle each other vertex
  meets it at most once and otherwise Mantel applies. Thus R ≤ 7.
  If R = 7, O is the Turán graph with parts of sizes 2,2,1 and one
  heavy vertex. The singleton must be heavy since deleting any other
  vertex leaves a diamond. If v is the singleton, each path vertex
  sees at most one of the other two parts, hence at most three vertices
  in O. Otherwise v is light. A light path vertex cannot see both
  members of the opposite pair, by the diamond on its edge to v.
  It also cannot see the singleton together with any member of that
  pair, by K₄-freeness. It has at most three neighbours in O. A heavy
  path vertex sees at most four and pays at least one unit of excess.
  This gives S ≤ 9. If R = 6, O either contains a triangle or has six
  edges and is all light, giving S ≤ 12.

* **k = 4.** At most five edges lie in O, and five force a diamond.
  Thus R ≤ 4. At R = 4 consider first an all-light O with four edges.
  If there is a triangle, a light path vertex sees at most one member
  of it, and a heavy vertex sees at most three members of O. Hence
  S ≤ 6. Otherwise O is a four-cycle. A light vertex sees at most two
  positions, since three induce a path. A heavy vertex contributes at
  most three after excess. Equality S = 9 would require all path
  vertices to see all of O, giving a K₄. So S ≤ 8.
  The other case R = 4 is a diamond with one heavy vertex. To have
  S ≥ 9 all path vertices would be light and each would see three
  positions of O. Each such triple includes both nonadjacent tips of
  the diamond. One tip is light, so its edge to b has both a and c
  as common light neighbours, impossible. Finally R = 3 implies
  S ≤ 11 since complete adjacency of P and O gives a K₄.

* **k = 3.** If R = 3, O is an all-light triangle. Each light path
  vertex sees at most one of its vertices, and each heavy path vertex
  sees at most two. Thus S ≤ 3. If R = 2, O is a triangle or an
  all-light path, so S ≤ 6.

* **k = 2.** If R = 1, O is a light edge vx. At least one path vertex
  is heavy by the diamond on vb. The neighbours of x on P are independent,
  so unless x sees both a and c we have S ≤ 3. If it sees both, at
  most one of a,b,c can be light. Light a,b give a diamond on va,
  light b,c give one on vc, and light a,c give one on vx. Again S ≤ 3.

The table substitutes these upper bounds into (2), using the largest
excess under test. Each row lists upper corners (R,S) and the resulting
values of 1524X+368F in the same order.

| k | E at most | Upper corners | Upper bounds | Required by (1) |
|---:|---:|---|---|---:|
| 5 | 22 | (7,9), (6,12), (5,15) | 11668, 12088, 12508 | 13232 |
| 4 | 22 | (4,8), (3,11), (2,12) | 13560, 13980, 12088 | 13992 |
| 3 | 20 | (3,3), (2,6), (1,9) | 13876, 14296, 14716 | 14752 |
| 2 | 16 | (1,3), (0,6) | 13876, 14296 | 15512 |

Every entry falls short. Since v accounts for one omission, the
claimed bounds follow.
