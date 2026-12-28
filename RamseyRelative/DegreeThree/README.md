# Degree three on the two terminal sides

These are paper proofs, with finite controls and four isolated
[Lean drafts](Lean.md). The uniform Ramsey-relative step remains
open. The strongest repair here uses both signs and the independent
sets of the **whole** side.

## What survives a one-deletion failure

Use the same ambient marking throughout. The host $G$ is K₄-free
of safe cap $C\ge4$, and $F$ is a good signed restriction of order
$N$. Each side keeps its own marked colour and all ambient bare
edges. Failure means that no triangle-free graph of order $N+1$
has independence at most $C$. It implies $N=M_3(C)$. We distinguish
this hypothesis from failure of a particular test.

* [Competing transversals](Transversals.md) proves both proposed
  hitting lemmas on $T=H_i-N_{H_i}[v]$ for degree three. The marked
  spoke test generalises to a choice of cover of the other colour
  in its link, with an exact alternating-walk obstruction. Two
  nonadjacent marked neighbours admitting solutions pay the deletion
  even if their solutions **coincide**. All comparisons of candidates
  are on the same side and remainder.
* [Repairs](Repair.md) proves that every vertex with **no old bare
  neighbour** in a failure has at least six old marked neighbours.
  At exactly six only one signed link pattern survives up to labels
  and colour exchange. It admits a degree-two signing, so a failure
  there requires $M_3(C)-M_3(C-1)=3$. This is a necessary condition,
  not a new assumption about Ramsey differences.
* If a vertex has degree three on both sides and **no good signing**
  lowers either degree below three, the all-marked case is repaired.
  With a marked spoke the remaining possibility is one bare neighbour
  and an alternating four-cycle. [Rigidity](Rigidity.md) forces all
  four marked neighbours to have at least eight marked contacts each,
  even after removing low-degree exterior vertices. [Repair §2](Repair.md)
  gives an exact two-vertex replacement criterion on a common exterior
  of order $N-6$. The case with three bare spokes is separate.
* [One-side restrictions](Structural.md) shows that at least two
  distinct spoke pairs lie on pentagons. It gives a weighted
  independence test, a simultaneous distance repair and a limitation
  of using only whole neighbourhood unions.

## Why the smaller-rank candidates alone cannot close the case

[Examples](Examples.md) constructs signed hosts on which every one
of the twelve named candidates contains an edge, including variants
with completion and liveness. [Forced signs](Forced.md) gives a
separate family in which **every** live route and **every** terminal
signing has this obstruction, even for the enlarged star tests.
Its proof constructs K₄-free signal senders by partite amplification
and identification of two centres. It is an existence construction.
All these hosts have other repairs. In particular they do not show
that an unrestricted counterexample exists or that two blocked
sides can evade all the new tests.

## Reproduce

From the repository root, with standard Python 3 and assertions enabled,
run the following commands to reproduce [Checks.txt](Checks.txt).

```bash
(
  set -e
  cd RamseyRelative/DegreeThree
  for f in replay.py structural.py links.py classify.py forced.py
  do
    echo "python3 -B $f"
    python3 -B "$f"
  done
)
```

[replay.py](replay.py) uses a fresh deterministic sample of 1,200
tripartite hosts. It computes the true ambient safe cap by branching
on forbidden edges and triangles. In half the samples it omits an
old vertex, retaining the original marking. It tests both signed
sides and counts the trace tests only when $\alpha(T)=C-1$.
The seed and generator are specified in the script. This sample
is independent of the earlier reported random experiment.

| Test | Result |
| --- | ---: |
| Degree-three roots, both signs counted | 4,848 |
| Roots attaining the residual cap | 806 |
| Pair and marked-spoke hits | 2,418 and 1,217 |
| Roots with two distinct named candidates | 699 |
| Roots with two candidates allowing new spoke covers | 708 |
| Coincident solutions on nonadjacent spokes, counted with multiplicity | 812 |
| Remaining roots with two unrestricted independent transversals | 98 |

Each detected pair of candidates is tested by constructing a repair
for a representative pair at that root. Every coincidence is checked
by deleting one member and constructing the repair. The script also
calls [examples.py](examples.py) on four sizes with and without the
local completion. The unforced local examples admit new spoke covers
despite failure of every original $Q$. The sender construction adds
constraints that prevent those changes.

[links.py](links.py) checks 3,164,812 choices of an independent pair
or triple in signed links through six vertices without isolates.
[classify.py](classify.py) checks the six-neighbour split.
[structural.py](structural.py) and [forced.py](forced.py) exercise
the abstract row tests and the local parts of the forcing construction.
The proofs do not infer anything about frequencies in first failures
from these small graphs.

## Remaining bridge

There is no guarantee of a common degree-three vertex or of one
whose degree stays at least three under every signing. The alternating
four-cycle with one bare neighbour, the all-bare case, degree two
after recolouring, unequal side degrees and higher degrees still
require arguments. The one-step results alone do not pay every
$k+1$-vertex debt. No numerical comparison floor, verified import,
or K₄-containing case was changed.
