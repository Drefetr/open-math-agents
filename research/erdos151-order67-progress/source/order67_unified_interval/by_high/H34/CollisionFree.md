# H34 after Trial without any collision reimbursement

The [Round 5 proof](../../inactive_recurrence/round5/README.md) through
`Trim` uses neither repair-credit row. This check replaces every stage
after that point. It does not use any conclusion from `Fixed`, `Last`
or `End`, nor the H35 exclusion. Both `inc` and `inc2` are removed before
any price is evaluated. No conclusion about the validity of the smaller
reimbursement is needed.

Run from the repository root with Python 3.11 or 3.12 and assertions enabled.

```sh
python3 -B order67_unified_interval/by_high/H34/CollisionFree.py
```

The [checker](CollisionFree.py) reads the pinned
[Trial](../../inactive_recurrence/round5/Trial.json.gz) masks and
[integer prices](CollisionFree.json.gz). The earlier stages and their
catalogue inputs remain separate prerequisites. Price discovery with
`--discover` additionally requires SciPy and NumPy and overwrites the
prices. Verification is independent of numerical solver output.

## Transfer of the comparisons

The 140 surviving $(e,c,D,X)$ cells have $a=33$, $r=0$, $H=34$.
The positive vertices are the 33 actives and possibly one mixed high,
so $n=33+m$ and there are $34-m$ pure vertices. Here $e$ is the
induced marked excess. The critical union excess satisfies $E\le e\le22$.
Every witness spans the 33 actives. Indeed omitting $s$ of them would
require $1\le s\le8$ by the earlier order floor 25. The individual
excess floor 16 and the union degree bound would then give
$E\ge16+8s-2\lfloor s^2/3\rfloor\ge24$. Thus deleting any active
gives both comparisons.

Use the [common model](../H35/Model.py) and its
[proof](../H35/Proof.md) at these class sizes, always with one required
active hit. All active, mixed and pure types have the same degree
limits. There are no inactive positions. The private table's limit
$33+m-p$ now agrees exactly with the number of positive outsiders.
The [degree-eleven checks](../H35/Eleven.md) do not depend on the
high count. The active deletion and second deletion formulas use $a,n$
and the pure count explicitly. All clipping and conflict sums use the
same incidences. The only possible marked exterior is one mixed five
with all five edges into the active set, so $S=0$, $T=c=5m$.
With $u=D-e-c$ the width caps become

$$
 V=594-D-u+26m-c,\qquad
 W_*=V+18(34-m)+2X .
$$

Round $W_*$ down to $8a+e+2c$ modulo four since bare edges
contribute four. Use the maxima of these two caps in each group.
The synthetic input field for $E$ is an upper bound only. The exact
right sides of the six equalities remain $D,e+c,u,X,c,0$.

## Additional rows and prices

Retain the Round 5 strict, omission and slack arguments. Write $\rho$
for triangles minus marked edges and $L$ for the edge count in each
marked link. The row `rankcost` sums $2L-3h$ to $6\rho$. The
[strict triangle theorem](../../simultaneous_selection/transition/Strict25.md)
and independence of the additional columns give $\rho\ge1$, hence
both `rankcost` and `rank` are at least six. For
$G(8),\ldots,G(13)=(0,0,513,513,1400,2596)$, the row `strict`
requires $\sum_A G(h)\le1524(e+c)-760\cdot33-312$. This follows
from the individual mixed slack budget as every upward step of $G$
costs at most 1524. On the two unmixed groups at $e=18,20$ impose
$\sum_A G(h)+312\rho\le2352,6619$ respectively, as in step 4 of the
[Round 5 argument](../../inactive_recurrence/round5/README.md).
The omission row is fifteen times the sum of the pure-root comparison
remainders plus $6(34-m)\rho$ minus six times the sum of $L-h$ on
positive incidences at pure roots. The same omission proof applies
because the exterior marked vertex, when present, has a five-cycle link.
No use is made of the three-zero maximum, pure shortfall or spread splits.

Partition by $(e,c)$ and the rounded width cap as below. For a group
use one price at its starting $B$ cap, then another only if the
first gives a nonnegative cap. Every step takes the maximum over all
its cells, using the [integer dual](../H35/Dual.py) and independently
the transposed weighted rows in [Check](../H35/Check.py). The mass
bound 13,000 still holds since there are at most 34 pure vertices.
A negative final bound contradicts $B\ge0$.

| $e$ | $c$ | Rounded width cap | Cells | $B$ caps before the final price |
|---:|---:|---|---:|---|
| 18 | 0 | at most 1366 | 38 | 27, 6 |
| 18 | 0 | 1370 | 8 | 27 |
| 18 | 0 | 1374 | 8 | 27 |
| 18 | 0 | 1378 | 6 | 27, 8 |
| 18 | 0 | 1382 | 4 | 27 |
| 18 | 0 | 1386 | 1 | 27 |
| 18 | 5 | all | 13 | 25 |
| 20 | 0 | at most 1368 | 33 | 27 |
| 20 | 0 | 1372 | 6 | 27 |
| 20 | 0 | 1376 | 5 | 27 |
| 20 | 0 | 1380 | 3 | 27 |
| 22 | 0 | all | 15 | 27 |

All 140 cells are excluded by 14 prices. This is a conditional
computer-assisted proof outside Lean, under the same reduced-host
and historical catalogue assumptions.
