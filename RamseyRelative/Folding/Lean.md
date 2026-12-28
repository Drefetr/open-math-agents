# Lean status of degree-two folding

[Fold.lean](Fold.lean) is a standalone source draft importing only
Lean's standard library. No Lean executable was available in this
workspace. The proofs have **not** been kernel-replayed. No endpoint
imports the file.

The namespace is `Erdos151.RamseyRelative.Fold`. The old vertex type
is the exterior type plus three separate constructors for $v,x,y$.
The relation `before G` gives $v$ exactly the neighbours $x,y$ and
makes $x,y$ nonadjacent, as required in a triangle-free input. The
new type is the same exterior plus one vertex, `none`. Each of
$G$'s two attachment predicates gives the exterior neighbours of
one of $x,y$. With a finite exterior, instantiate the shared weight
`m` on exterior subsets by their cardinality. The size functions
count the remaining exceptional vertices explicitly.

| Declaration | Claim |
| --- | --- |
| `triangle_iff` | For a triangle-free input the output is triangle-free iff no five-cycle crosses $v$. In these coordinates such a cycle is precisely $v,x,a,b,y,v$ with distinct exterior $a,b$. |
| `project_independent`, `expand_independent` | The projection keeps the merged vertex iff both neighbours were chosen. Expansion uses either both neighbours or $v$. |
| `cap_iff`, `exact_iff` | The old upper bound, respectively attained maximum, at $a+1$ is equivalent to the new one at $a$. |
| `blocked_fold` | If every independent set misses a maximum on the old graph, so does every independent set on the fold. |
| `critical_fold` | Edge criticality at the cap descends to the fold even when it has triangles. |
| `no_square` | Criticality excludes a common exterior neighbour of $x,y$. |

For blockedness expand an arbitrary new independent set. Choose an old
maximum avoiding its expansion. Projection yields a disjoint maximum
on the new graph. For criticality take any new edge and an old edge mapping to it.
A witness after erasing that old edge cannot contain $v$ with either
neighbour, since the erased edge is not incident to $v$. Its projection
loses at most one vertex and any remaining conflict must be the new
edge. For the last statement, if both $x,y$ see $b$, a witness for
erasing $xb$ cannot contain both $y,b$. Its oversized projection would
therefore have no conflict even at the new edge, contradicting the cap.

Run `lean RamseyRelative/Folding/Fold.lean` in a configured checkout
to check the source and its six axiom reports. A project bridge would
identify the complement of the three distinguished vertices with the
exterior type and transfer the two sizes along those equivalences.
That bridge and the edge-gluing step are outside this file.
