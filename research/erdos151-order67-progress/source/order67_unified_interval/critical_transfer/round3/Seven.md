# Restoring seven exterior positions

Let G be a K₄-free graph of order 67 with no safe fourteen-set. Safe means
no triangle and no ambient bare edge. Let C have 25 vertices and induced
minimum degree at least eight. Count **all** edges between C and the
exterior. Write B for the number of ambient bare edges within C.

* If B = 0, every safe seven outside C has at least **15 contacts** into C.
  At equality the contacts are bare and have 15 distinct endpoints in C.
* If B ≤ 1, every safe seven outside C contains a vertex with at least
  three contacts into C.

These are new computer-assisted deductions. They require neither
noncolourability nor an exterior degree distribution. In particular they
apply to the support of an individual witness.

## Consequence for the count of exterior vertices

Suppose the inherited marked graph in the exterior admits a good colouring.
Take the triangle-free comparison graph of all bare edges and one colour.
Every independent set there is safe. The classical bound R(3,7) ≤ 23
([project references](../../../Erdos%20151%20Research%20References.md))
limits the number with at most two contacts to 22. Therefore the number
N with at least three contacts is **at least 20** for B ≤ 1.

This gives an alternative finish to the clean 114-edge exclusion using the
local charges of [Cap.py](Cap.py) and [AuditCap.py](AuditCap.py). The
required surplus for B = 0 is at least 20 · 88 = 1760, above the 1565
available, without using the count of four-contact vertices. The clean
charges require B = 0 even though the new N bound also holds at B = 1.

There is a further bookkeeping consequence when B = 0. For y in the
exterior put k(y) = |N(y) ∩ C|, q = |N(y) ∖ C|. When q ≥ 7,

    Σ k(x) over x in N(y) ∖ C ≥ 3q−6.

Indeed the cheapest seven cost at least 15 and the seventh costs at
least three. At equality all contacts from those q vertices into C
are bare and have distinct C endpoints. To see this for q > 7, the
last q−7 terms must equal three, so at most six terms are below three.
Any eight including all the cheaper terms cost 18. Apply the bare,
distinct equality case of [RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md)
to these safe eights. Any pair can be included in one of them. At q = 7
use the first result above directly. Bareness then makes every one
of these endpoints miss y, giving the additional equality restriction

    3q−6+k(y) ≤ 25.

## Inputs and restoration

Use the elementary local degree estimate of
[RestoreOne](../../inactive_recurrence/closure43/RestoreOne.md), equation
(1). The induced maximum degree on C is at most 12, and at any vertex of
induced degree 12 the sum of its neighbours' induced degrees minus eight
per neighbour is at most four. The check below adapts the restoration
argument of [EightBare](../../inactive_recurrence/closure43/EightBare.md)
to seven labels. It generates its graphs from scratch.

Fix a safe seven S outside C and call its members labels. A private vertex
has exactly one neighbour in S, its owner. Start Z with the z vertices
of C missing S. For each label move to Z a largest independent subset
of its private vertices joined to it by marked edges. Let m count the
moves and n = z+m. These choices are independent within each label.
No bare edge or triangle can straddle S and Z. No safe seven can lie in Z.

For each label we may use an independent group of its private vertices
outside Z. When restoring groups to Z, drop their owners from S. There is
still no forbidden edge or triangle across the two sides. Consequently
Z and any i groups admit no safe (7+i)-set. For the group tests discard
any group necessary to avoid a bare edge from a group to Z or between
groups. At B ≤ 1 this costs at most one group and only when b = 0, where
b counts bare edges within Z.

The finite check gives these restrictions on the retained groups.

| n | b | Restrictions |
|---:|---:|---|
| ≥13 | 0 or 1 | No base Z |
| 12 | 0 | No group of size at least two |
| 12 | 1 | At most four groups of size at least two |
| 11 | 0 | No group of size three and at most five groups of size two |
| 11 | 1 | At most six groups of size at least two |

**At B = 0.** Suppose the number w of contacts is at most 15. Then
z ≥ 25−w ≥ 10. There are P ≥ 2(25−z)−w private vertices. At m = 0
all private edges to S are bare, so each private group is independent.
At m = 1 all remaining marked private contacts have the same owner as
the moved vertex and are adjacent to it. They are independent by
K₄-freeness, and the bare private contacts at that owner miss them
by bareness. Thus all P−1 remaining private vertices are usable. At
m = 2 the marked private contacts number at most five. Indeed a
triangle-free graph with independence number two has at most five
vertices, and two such groups of independence number one have at most
four vertices in total. Hence at least P−5 bare private contacts are
usable.

At z = 12 there are at least 11 private vertices and no move is possible,
exceeding the capacity seven. At z = 11 there are at least 13 private
vertices. With no move the capacity is seven plus five, and with one
move it is seven. At z = 10 necessarily w = 15 and all 15 contacts are
private. One move would require capacity 14 at n = 11, and two moves
would require capacity at least ten at n = 12. Thus m = 0, proving
the first claim.

**At B ≤ 1.** Suppose that each of the seven labels has at most two
contacts. Then z ≥ 11. At n = 11 there are seven independent private
pairs. At n = 12 there are at least five. Indeed if z = 12 then the at
most 14 contacts reaching 13 positions either miss one slot or have one
collision, spoiling at most two pairs. If z = 11 then one pair is lost
to the move. Even allowing the discard above contradicts the table in
each case.

## Exact check

The checker adds one vertex at a time to an empty base or to a protected
bare edge. The new vertex's neighbours form a safe mask. The new vertex
must be of maximum current degree among positions other than protected
endpoints. Deleting such a maximum in reverse gives an allowed order for
every realisation. An old safe set extends by the new position exactly
when it meets this mask independently. Reject any safe seven and merge
isomorphic bases only after checking an explicit permutation preserving
the protected pair. The same extension rules apply to isomorphic bases.

Each member of a retained group offers a safe mask of neighbours in Z.
Repeated masks are allowed. The tests are as follows.

1. For a pair in one group, every safe six in Z must meet one of its
   masks in an edge. Otherwise restore the pair and drop its owner.
   For three members also test every subpair, and require every safe
   five to meet some mask in an edge.
2. For two pairs of different owners, take any safe five meeting all
   four masks independently. Restoring both pairs would give nine safe
   vertices unless there is a triangle through this five-set and a
   cross edge between the pairs. Its endpoints must have independent
   mask intersection by K₄-freeness. The union of those possible
   intersections must meet every such five-set.
3. At any vertex of Z count its degree within Z and add, for each
   group, its number of neighbours in that group less one, clipped
   below at zero. The total is at most six. Indeed these neighbours
   and the neighbours in Z lie in one safe neighbourhood. We can add
   all seven labels except the owners of groups used. Also require
   partial induced degrees at most 12 and the degree-12 neighbour
   bound on all known neighbours within Z.
4. For the sum of induced degrees over Z try every subset X of its
   actual degree-12 positions. Start with 11n+|X|. At x in X let a
   count its neighbours in X. Then a ≤ 1 and the neighbours of x
   within Z together cost at least 3 deg_Z(x)+a−4 of this allowance.
   Subtract the largest nonnegative loss, then maximise over X.
   Deduct twice the number of edges in Z. The remainder bounds the
   total size of all selected masks.

The pair search tries lists with repetition in nondecreasing cost
order, breaking ties by mask values. Each later pair costs at least
as much as the current one. The last entry of each prefix row must
be zero. The group tests only impose necessary conditions.

Run from this directory with C++17 and assertions enabled.

    g++ -std=c++17 -O3 Seven.cpp -o /tmp/Seven
    /tmp/Seven | diff -u Seven.txt -

[Seven.txt](Seven.txt) reports the base, mask and prefix counts.
The finite check and graph argument are outside Lean.
