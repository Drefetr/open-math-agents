# A bipartite transversal can use up the entire lower rank

**Negative answer with both original anchors fixed.** For each of
the two shores of each sign there can be a bipartite outside
transversal, with a simultaneous solution of every top, near and
triangle test, yet **no** choice of the five remaining rows gives
the [direct seven-site repair](../Private/Seven.md). These are
actual signed K₄-free hosts. The [live version](Live.md) persists
after every live route of any prescribed positive length and
every good terminal signing.

## Where every component orientation fails

Keep the signed exterior $J$ on the common $N-6$ labels $P$.
Put $b=C-1$, $m=b-2=C-3$ and $Z=P-(A\cup A')$ for the points
outside the two original anchors. An outside transversal lies
in $Z$ and hits every independent $b$-set of $J$. The joint
near test on the anchors gives $\alpha(J[Z])\le m$.

Use rows $A,Y,A',U,V,W,T$ at $x,y,z,u,v,w,t$. The site edges
are $xy,yz,xv,zv,yt,uv,vw,wt,tu$. Two consequences suffice.

* $Y,V$ are independent in $Z$ and $L=Y\cup V$ is an outside
  transversal, since the sites $y,v$ can be taken together.
* $K=U\cup W$ is disjoint from $V$ and must hit every independent
  $m$-set in $Z$, since $x,z,u,w$ can be taken together.

Thus a repair requires $|V|\le m-1$ and **$|L|\le 2m-1$**.
In [Obstruction](Obstruction.md) every bipartite outside transversal
contains a particular bipartite one of size $2m$. Every flip forces
$|Y|=|V|=m$ without overlap. The lower trace missed by $K$ is $V$
itself. Together with $x,z,u,w$ it gives $C+1$ independent vertices.

There is a further test one point below this obstruction. If a
successful support has size $2m-1$, the rows partition it with
$|Y|=m$, $|V|=m-1$. Exactly one component is unbalanced by one,
and its larger part must go in $Y$. Indeed putting all larger parts
on one side still gives an independent set of size at most $m$,
so the sum of absolute imbalances is at most one. Every point of
$Z-V$ anticomplete to $V$ must go in $K$ to hit the corresponding
lower trace. These points form a clique by the rank bound, hence
there are at most two. If there are two, they must split between
$U,W$. None of these points can go in $T$.

## Proof map

1. [The construction](Obstruction.md) forces a path by tops with
   singleton outside projections. A point seeing both colours of
   this path is unavailable to a bipartite transversal. Further
   tops force the remaining labels using paired slots in binary
   trees. This works on all four orientations in one host.
2. [Bare edge selection](Separation.md) proves existence of a
   simultaneous choice of cross edges preserving all witnesses and
   triangles. Its expansion estimates control every mixed safe
   set, giving the exact ambient cap. This is a probabilistic
   existence proof for arbitrarily large caps.
3. [Upper tests and repair](Obstruction.md#6-all-upper-tests-really-do-pass)
   exhibit rows passing both upper ranks together, then a repair
   changing just one anchor incidence when the other five rows
   are free. [Live deletions](Live.md) preserve the obstruction,
   yet the entire debt there can also be restored with every old
   signed pair fixed by a different construction.

## Other transferable tests

* [Joint flips](Flips.md) treats both bipartite supports and the
  last row together. For fixed supports, the disjunctions of
  signed equations reduce exactly to any subfamily maximizing
  clause count minus graphic rank. A forest extends a solution
  to the remaining clauses. Lower contacts with identical trace
  coverage can differ in feasibility.
* [Common cores](Gadget.md) bounds what singleton projections
  alone can force in genuine hosts. Under simultaneous independent
  blockage their union has rank at most $b-4$. This explains why
  the path needs a second stage. The same method gives positive
  tests using a repeated row.
* [A single residual rank](Rank.md) pins one old row from each
  shore on a missing cross pair. Adjoining one old site to an
  induced graph combines the near and lower conditions. The bare
  neighbour's row and opposite triangle witnesses give contacts
  for all residual maxima.

The examples impose no extremality, bare completion or independence
criticality. They leave open the direct graph with freely chosen
anchors, other seven-site graphs on the same exterior and the
uniform Ramsey-relative comparison. A more selective next question
is whether deleting one anchor incidence always suffices under
the four bipartite hypotheses.

## Controls and proof status

Run at repository root with Python 3.10+ and compare with
[Checks.txt](Checks.txt).

~~~sh
set -e
for script in forcing plant flips gadget rank; do
  echo "python3 -B RamseyRelative/Components/$script.py"
  python3 -B "RamseyRelative/Components/$script.py"
done
~~~

[forcing.py](forcing.py) checks the imported core, odd paths,
32,766 leaf subsets and 384 flips in small models.
[plant.py](plant.py) checks four prescribed skeletons through
3,290 vertices, including 3,272 planted top tests and 340,520
single removals from those tops. These finite controls do not
sample the asymptotic separation lemma or certify the cap of
the skeletons. [flips.py](flips.py), [gadget.py](gadget.py) and
[rank.py](rank.py) check the separate reductions and examples.

[Capacity.lean](Capacity.lean) is an isolated, uncompiled draft
over [Candidates.lean](../DegreeThree/Candidates.lean).
The theorem `lower_obstruction` uses `odd_colours`,
`blocked_points_avoided` and `force_points` to pass from two
families of top witnesses to a missed lower trace. Next instantiate
the cardinality rules with finite sets and combine the result with
the site occupation test. The host construction, witness production,
probabilistic estimates and live version are paper arguments.
No Lean executable was available here. No endpoint imports this work.

~~~sh
(
  set -e
  build=$(mktemp -d)
  (cd RamseyRelative/DegreeThree && lean -o "$build/Candidates.olean" Candidates.lean)
  cd RamseyRelative/Components
  LEAN_PATH="$build" lean Capacity.lean
)
~~~
