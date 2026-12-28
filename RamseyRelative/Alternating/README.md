# One bare edge and the alternating four-cycle

Let $G$ be K₄-free with safe cap $C=b+1\ge4$. A safe set contains
no ambient bare edge and no triangle. On a signed old set $F$ of
order $N$ each side $H$ keeps the bare edges and one marked colour.
Both are triangle-free, and every side-independent set is safe.
The common root $v$ has one bare neighbour $p$ and four marked
neighbours $W=R\cup B$ in $F$. Their link is the alternating
four-cycle of [Repair §2](../DegreeThree/Repair.md). All arguments
use the same labelled exterior $P=F\setminus(\{v,p\}\cup W)$.

**The original two supplements cannot be forced uniformly.** Even
the same exterior maximum can defeat both signs after every live
route and for every good terminal signing. The [subsequent
study](../Blockage/README.md) exhibits simultaneous failure even
for arbitrary new neighbourhoods with $H-v$ fixed on a prescribed
pair of signs. The positive live-debt question remains open. An unrestricted
repair may also change old edges. All positive conclusions here
gain one vertex at unchanged cap.

## What the two lists give

* [Splitting the contacts of a missing pair](Split.md) gives a
  cap-independent sufficient condition. In particular, if on one
  sign the independent sets of $P$ at **each** size $b,b-1$ are
  contained in those of the other sign, there is a repair keeping
  that exterior. This includes all identical exterior graphs.
  The proof builds two completions of an order-$N-4$ graph of
  cap $b$. It can rewire the boundary outside $P$.
* If repair fails, each of the four cross pairs needs a near
  witness on the sign missing its edge and a shared contact
  demanded on both ends. The four centres are distinct.
  Even allowing exterior additions forces two opposite-sign
  witness edges per centre, each supported by a triangle through
  another exterior vertex. [Conflicting demands](Demands.md)
  realises these conditions together. In one family the top
  lists have no demands and the near lists create all conflicts.
  Simple adjacent replacements still work on both sides.
* [Seven new boundary vertices](Boundary.md) gives a different
  repair using just the two ranks, a necessary support condition
  for any seven-site replacement, and a sharp example in which
  one contact outside the guards is necessary and sufficient.
  Another option changes only the contacts of $p$ before making
  the original two-vertex replacement.

## What keeping the old edges requires

* [Exact pair test](Pair.md) enumerates the boundary choices
  for arbitrary neighbourhoods. Two twelve-vertex hosts have
  identical rows and both lists on both signs but disagree on
  the legality of a prescribed adjacent pair. The missing
  constraint is at size $b-2$ through $p$ and two shore vertices.
* [Examples and a rank-four theorem](Example.md) proves that
  if all other edges are bare, $C=5$ and $p$ has four exterior
  neighbours, at least one sign always admits an adjacent
  replacement with $H-v$ unchanged. A separate small example
  has **no** adjacent or nonadjacent replacement on red but
  many on blue. The live construction at arbitrary debt concerns
  the original supplements only.

In a simultaneous failure of the exact pair test any star avoiding
$p$ must use a whole missing pair within $W$. The
[mixed-star analysis](../Blockage/Joint.md) addresses this case.
The [cap-seven example](../Blockage/Search.md) shows that all
stars can require $p$ on **both** signs. For an unrestricted
one-step obstruction one may additionally impose $N=M_3(C)$ and
all the two-rank restrictions above. None of the examples claims
such extremality. Paying a larger debt requires further steps.

## Reproduction

Run from the repository root with Python 3.10 or later.

```sh
set -e
for f in example split boundary demands
do
  python3 -B "RamseyRelative/Alternating/$f.py"
done
```

[Captured output](Checks.txt) includes the checks of 318,498 abstract
row tuples and 13,842 labelled triangle-free graphs of order seven
with independence number at most three. The examples are checked
as actual graphs. The larger live families have paper proofs.
[Lean drafts and replay commands](Lean.md) are separate from all
endpoints and have not been compiler-checked.
