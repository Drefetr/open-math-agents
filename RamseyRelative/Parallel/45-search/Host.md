# Signed hosts and the four possible full links

## 1. Classification of a minimally inconsistent ten-edge link

**Paper theorem.** In a K₄-free host, take one root and the graph on its
marked neighbours in the remainder. Require exactly ten link edges with
five of each sign. The edge of sign $s$ forbids assigning $(s,s)$ to the
two spokes. Assume inconsistency and consistency on removing *each*
clause. Up to labels, global inversion and unused variables, there are
exactly **four** signed links. The number of used spokes is eight or
nine. In particular the narrower pattern of 31 is forced precisely at
nine.

In this list all paths have disjoint interiors, and signs alternate on
each path. An end sign is the sign of the edge incident there.

* **Nine.** Two pentagons meeting just at a hub, with sign words 01010
  and 10101 read from the hub.
* **Eight, two branch vertices.** Four paths between the same ends, of
  lengths 2, 2, 3, 3. Their ordered end signs are 01, 10, 00, 11
  respectively.
* **Eight, four branch vertices.** Subdivide a $K_4$. Assign majority
  sign 0 at two vertices and 1 at the other two. On a perfect matching
  use the opposite of each end's majority there. On every other path
  use the majorities. Equal end signs give length 1 and unequal signs
  give length 2. There are two types according as the matching pairs
  equal or opposite majorities.

This local classification applies to each root separately even for
overlapping links. [Retention §7](Retention.md) gives a separate paper
realisation of all four types with selected three-deletion walks. In fact when the three roots are independent and
the host is exactly their union with the remainder, every marked spoke
is used. A triangle marking it needs a second endpoint in the
remainder. Isolates may be dropped if a larger variable domain was used.

**Proof.** The link is simple and triangle-free by the host hypotheses.
Work only on variables occurring in clauses. The graph is connected,
since one inconsistent component would suffice. Every vertex sees both
signs, since a vertex seeing only one could satisfy all its incident
clauses simultaneously, contradicting minimality. Thus minimum degree is
two. A bipartite graph always works by assigning the two parts opposite
values. With ten edges the order is at most ten, and equality gives an
even cycle. Mantel's bound gives at least seven vertices (sum the
inequality $d(x)+d(y)\le n$ over edges and use Cauchy).

At seven vertices a shortest odd cycle has length five, since a spanning
induced seven-cycle has too few edges. Each of the two outside vertices
sees at most two cycle points. Both must see two and be adjacent to one
another. Their cycle neighbourhoods are disjoint and each is the
cycle neighbourhood of a cycle point, with the two corresponding points
adjacent. This is the pentagon with two adjacent points each duplicated
as independent twins. The degree-two point opposite the doubled edge
can be removed leaving a bipartite graph. Flip that bipartition if
necessary so one of the removed point's neighbours avoids the sign of
its incident clause. The removed point can satisfy the remaining clause.

Suppress the degree-two vertices. Each resulting path has alternating
signs, so it forbids precisely the ordered pair of end signs. Indeed
starting with that first sign forces successive assignments through
the path, and if either end avoids its sign one can fill from the other
end. A broken path imposes no constraint since each half can be filled
outwards. Consequently all resulting constraints are still individually
necessary. A loop must forbid one value, hence has equal end signs and
odd length at least five. Nonloop paths joining the same pair have
combined length at least four by simplicity and triangle-freeness.
There is a branch vertex, since a connected all-degree-two link cannot
meet the conditions.

At nine vertices the excess over degree two sums to two. A single
degree-four point gives two loops, both pentagons, forbidding opposite
values. Two degree-three points would have either three paths (at most
three of four assignments excluded) or two loops and a path (at least
eleven edges).

At eight vertices the excess is four. Write $k$ for the number of
branch vertices, so $1\le k\le4$ and there are $k+2$ paths including
loops.

1. One branch point would require three loops.
2. With two branch points, two loops leave no room for a path. A single
   loop leaves two assignments, so at most two further constraints are
   needed. Without loops the four paths forbid all four ordered pairs,
   two even paths and two odd. An odd path of length one would force
   each even path to have length at least four, exceeding the budget
   with the other odd path. Thus the lengths are 2, 2, 3, 3.
3. With three branch points a loop leaves at most five edges for four
   more paths. At least two paths would be parallel, requiring at least
   six edges in total for those four. Without loops the degrees 4, 3, 3
   give double paths $AB,AC$ and a single $BC$. For each value at $A$,
   the double paths leave nonempty choices at both $B,C$. Otherwise,
   say both $AB$ constraints were used to block both $B$ values, they
   would be inactive at the other value of $A$. Then the two $AC$
   constraints would have to block both $C$ values there since $B$ would
   be free. This makes $BC$ redundant. Hence both values at $A$ must
   force the one pair forbidden on $BC$. Within each double path the
   signs at $A$ differ and the signs at the far end agree. The combined
   length is odd and at least four, hence at least five. There is no
   room for $BC$.
4. With four branch points all are cubic. A loop leaves just five
   edges for five paths, which would give a simple triangle-free graph
   with five edges on four points. Without loops the multigraph is a
   $K_4$ or two doubled pairs joined by a matching. Indeed a doubled
   pair has two remaining incidences, which must go to distinct other
   points to fill their degrees. A tripled pair would disconnect.

   At each vertex draw an arrow along its unique minority incidence.
   Assigning all minority values works unless two arrows choose the
   same edge. Suppose exactly one edge $AB$ is chosen twice. Each
   other vertex is a follower of whichever of $A,B$ it reaches first
   by iterating the arrows, if either. It could reach neither if the
   two others point to each other on different parallel edges.
   Pick a side with at most one such follower, say $A$.
   Give $A$ and all its followers their majority values and everyone
   else their minority values. A minority-minority violation is
   impossible. A mixed violation would require the minority vertex to
   point into the chosen group and hence belong to it. A
   majority-majority violation therefore needs one follower and a
   second, parallel edge between it and $A$, since the arrow edge
   itself is safe. Both choices of side must fail, so both $A,B$ have
   one follower and a doubled edge to it. But each doubled pair forces
   its leader to take the minority value (otherwise the follower's
   two choices are both forbidden), contradicting $AB$ without even
   using the edge between followers.

   There must be two disjoint edges chosen twice. They each require
   at least one majority choice. The remaining four edges, all majority
   at both ends, must prohibit every choice of one majority vertex
   from each pair. This requires exactly the four cross pairs and hence
   a $K_4$. Five clauses per sign give ten incidences per sign.
   Each of the four degree-two points contributes one per sign, so
   two branch points have each majority. The two same-majority paths
   are odd and the four others even. The ten-edge budget forces their minimum
   lengths. The matching cases differ since the minority pairs use
   length one in one case and length two in the other.

Conversely these constructions are triangle-free with five clauses per
sign. On suppression, the two loops or the four parallel paths minimally
exclude all choices. In the $K_4$ case dropping a minority-pair
constraint allows a single majority choice on the other pair, while
dropping a cross constraint allows exactly its two ends to use their
majorities. Breaking any original path releases its constraint. This
proves the list without relying on finite search.

## 2. Host interface and proof replay

Use Python 3.10 or newer, standard library only, from this directory.
The following input has three independent roots with **identical**
nine-variable links. Every individual release works. It is a control
because the ambient graph admits a different good signing (colour
all link edges alike and all spokes oppositely).

```bash
tmp=$(mktemp -d)
python3 -B -c 'import json,host_tests as t; print(json.dumps(t.cones(list(t.links())[-1])))' > "$tmp/cones.json"
python3 -B host.py "$tmp/cones.json" --limit 100000
python3 -B host_tests.py -v
```

`host.validate(data, limit=None)` accepts an object with these fields.

| Field | Meaning |
|---|---|
| n, cap | Total order and upper bound $C\ge4$ on ambient safe size |
| edges | Distinct pairs of labels in $0,\ldots,n-1$, each smaller endpoint first |
| roots | Empty for a terminal control, otherwise the last three labels in actual deletion order |
| one | Sign-1 edges among ambient marked edges on the remaining initial segment. All other surviving ambient marked edges receive sign 0 |
| walk | Optional list of three first-trial labels, one per actual deletion |

Only status `genuine` certifies the host and actual walk hypotheses for
the given signing. Without `walk` the status is `control` even if all
root formulas pass. Empty roots allow no walk. Nonempty roots require
all three formulas, even for a control. A failed validation raises
`ValueError` (CLI exit 1). A node limit or recursion-depth cutoff raises
`TimeoutError` (UNKNOWN, exit 2). The optional limit counts recursive
safe-set states, spoke assignments, live-subgraph visits and recursive
signing states, with no default cutoff. A process killed by an external
time or memory limit also gives no verdict. This exponential checker
is intended for finite inputs. No solver verdict or paper assertion is
accepted as a walk proof.

The output contains the two side inputs in sign order. Replaying from
the host and proposed trial labels recomputes the entire report. The
release record $[x,y,A]$ gives the variables set to 1 for the sole
violated clause $xy$ (unused variables default to zero). The
`pattern31` flag follows the two actual cycles. The implementation
checks the full constraints directly, independently of the paper
classification.

* The common neighbourhood of every edge must be independent to exclude
  $K_4$. Emptiness determines bare edges once, before any deletion.
  An increasing safe-set search excludes later ends of bare edges
  at their first end, and the last point of each triangle when both
  earlier points are selected. Reaching $C+1$ disproves the cap.
  Every surviving triangle must have both signs, which makes both
  returned graphs triangle-free with every independent set safe.
* A surviving edge between two marked neighbours of a root was marked
  by at least that root. All such edges enter the formula even when
  no terminal triangle contains them. For each root separately the
  checker exhausts assignments on all variables occurring in the ten
  clauses. It requires no satisfying assignment and a single-failure
  assignment per clause. A one-sign variable is excluded by the
  elementary necessity above.
* For any edge subset two-colourability means that every triangle has
  both colours. The checker branches on both values of an unassigned
  edge, forcing the third colour opposite any two equal ones and
  rejecting completed monochromatic triangles. Edges outside triangles
  are unconstrained. Constraints split by common edge variables.
  A minimal bad edge set lies wholly in one component.
* To recover the exact **live** set, within each bad component greedily
  remove edges while retaining badness. By monotonicity this yields
  an edge-minimal witness $W$. Record all endpoints. Every other
  minimal witness omits an edge of $W$, so recurse on the original
  candidate minus each edge of $W$. Repeated candidates and candidates
  with all endpoints already known live are unnecessary. This finds
  the union of all minimal-witness supports, including witnesses on
  proper edge subsets of the induced graph.
* In the current remainder compute $M$ into that live set with **all**
  ambient marked edges, and $B$ into the remainder with ambient bare
  edges. At every prefix the live set must be nonempty, proving in
  particular ambient noncolourability. The trial must be live and
  maximise $2M+4B$. If removing it gives colourability, that exact
  choice must terminate. Otherwise discard the trial and require the
  actual live deletion to maximise $3M+2B$ on the unchanged state.
  Test the result of that deletion. Only deletion three may stop,
  and it must stop. These are exactly the minimisations in
  [route_suffix](../../../Cap19Research/AdaptiveClosure/lean/Trace19.lean)
  upon substituting
  [shortfall](../../../Cap18Research/Lean134/sources/Baseline.lean)
  and [adaptiveScore](../../../Cap18Research/Lean134/sources/AdaptiveCap.lean).
  Reports include the live labels, their $M,B$ pairs, payment and
  energy $\sum_{v\text{ live}}(M_v-8)$. This checks actual selection
  and stopping, with no appeal to a chosen value of a witness floor
  and no claim to reprove the Lean payment theorem.

## 3. Test scope

Six test groups cover overlapping cones for all four types and both
sign inversions, attempted false walks, host corruptions, cap checks
against direct subsets on 120 seeded order-nine draws (testing $K_4$
when present), cutoffs, witness coverage and both stopping branches.
The nine-variable cone example has order 12, cap 9, 37 marked edges,
zero bare edges, 30 triangles and 30 release assignments, and both
sides have five edges.

The route engine is also exercised separately on three disjoint $K_6$
copies and on two $K_6$ copies sharing a point with three leaves at a
different point. In the latter the first trial fails and the adaptive
choice stops. These **contain $K_4$** and are rejected by the full host
validator. No passing genuine three-deletion input is asserted here.
