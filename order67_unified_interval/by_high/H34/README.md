# Bare-spoke audit and the reduced lower bound

**Under the project's reduced noncolourable order-67 hypotheses, $H\ge36$.**
The [reduction](../../integration/MiddleAudit.md) can increase the high count.
This deduction does not give $H_0\ge36$ before reduction or an example at
36. The graph arguments and integer certificates below are computer-assisted
and outside Lean.

## Where the earlier proof broke

At a saturated positive start $v$, suppose two nonbare users $x,z$
are assigned to the marked position $y$ in $N(v)$. They must be adjacent,
and some retained $w$ must see them both. Otherwise they could replace
$y$ in the safe thirteen. The old proof charged half of each isolated
path through $w$. Isolation alone is insufficient. If $vw$ is bare,
the bare-then-marked paths $vwx,vwz$ already contribute zero to the
supply. There is no isolated marked-path loss to spend.

[Audit.py](Audit.py) constructs a 26-vertex local test, checks the degree
cap, absence of a four-clique and absence of a safe fourteen, and verifies
the following features directly.

* Both $v$ and $y$ have degree thirteen. The common graphs at $(v,x)$
  and $(v,z)$ have single edges $ya$ and $yb$ respectively, each with
  isolated $w$. The adjacent pair $x,z$ has exactly $y,w$ as common
  neighbours in $N(v)$, with $vw$ bare.
* In the reverse direction, $u$ has the unique contact $v$ in $N(y)$,
  with $vu$ bare. Thus the marked step $yv$ also participates in a bare
  repair on a **different** continuation.

Consequently the former one-credit argument for $h[R>0]$ at a positive
middle does not separate the two uses. This tests the local inference
only. It supplies neither a reduced counterexample nor a disproof of
the aggregate inequality by other means. In the historical price files
the affected row has nonzero weight in 101/130 Fixed, 81/154 Last and
18/34 End prices. Those files now serve only as diagnostics.

The [H35 proof](../H35/Proof.md#positive-starts-and-the-repair-debit)
allows $hR$, indexing the credit by both edges. The same continuation
$y,v,w$ cannot serve a bare repair and this collision, since $x,z$
already give an edge in the common graph of $y,w$. A different
continuation $y,v,u$ has its own credit. The H34 exclusion below
dispenses with collision credits entirely.

## Two replacements from the same 140 cells

The [Round 5 calculation](../../inactive_recurrence/round5/README.md)
through Trial uses neither affected row. Both routes start from its
exact $(e,c,D,X)$ choices, with $a=33$ and $E\le e\le22$.

1. [CollisionFree](CollisionFree.md) drops both rows before constructing
   the prices. Fourteen integer prices on twelve groups give a negative
   upper bound on the nonnegative internal bare edge count in every
   group. The [integration audit](../../integration/round5/update/A2.py)
   reconstructs the partition and verifies the bounds separately.
2. [Path33](Path33.md) compares overlapping omissions from prescribed
   paths. It proves that an individual order-33 critical witness requires
   at least 143 edges. Since every witness here spans, this removes 125
   cells. [Path33End](Path33End.md) eliminates the fifteen at
   $(e,c,D)=(22,0,22)$, $83\le X\le97$, with three price chains using
   zero weight on the disputed row. This route needs no H35 incidence
   model. The two routes share the earlier graph and catalogue inputs.

## Checking the endpoint

[Lower.py](Lower.py) matches full masks by $(H,a,E,D,e,j)$, including
any holes. The integrated record masks are unchanged. Fourteen certificate
references in the decision ledger now point to the replacement.

| Reduced slice | Input records | Record/X pairs | Remaining pairs |
|---|---:|---:|---:|
| 34 before the order-25 floor | 772 | 3,666 | 3,448 |
| 34 after that floor | 739 | 3,448 | 0 |
| 35 after the Round 5 intersections | 579 | 3,140 | 0 |

[H35](../H35/README.md) checks all 6,167 placement/X choices above
these last 3,140 pairs. Path32 excludes 2,401 choices and eighteen
integer prices exclude the other 3,766. The initial H35 projection
uses System and Next, independently of the old H34 refinement.

From the repository root, use Bash, Python 3.11 or 3.12 with assertions,
GNU coreutils, a C++17 compiler and an LF checkout.

```sh
bash order67_unified_interval/by_high/H34/replay.sh
```

This runs the local example, the revised Round 5 specialist replay, the
second route, the integrated checks, the H35 replay and the final mask join.
It starts from the reconciled Round 5 inputs. The earlier bound of 34
uses the [through-25 result](../../../Order67G11TwentyFive.lean),
[26–29 checks](../../../order67_lower/VerifyLowerFrontier.py),
[30–32 checks](../../../order67_lower33/) and
[reduced 33 omission proof](../../integration/Omission.md).
The audit also replayed the earlier integer checks through 33, including
all 24 negative omission bounds. Historical graph theorems, link
classifications, Ramsey inputs and the earlier Lean result are imported.
See the [dependency ledger](../../integration/round5/update/Dependencies.md).

## Later counts and historical diagnostics

The [repaired H36 proof](../H36/README.md) now removes the entire repair
row. Together the two checkpoints give **reduced $H\ge37$**. The
[current diagnostic](Exposure.py) checks all 67 replacement prices and
the eight previously failed final cases. H37 changed its allowance at
[52f0f2a](https://github.com/Drefetr/open-math-agents/commit/52f0f2afad1ce37fb30e595d25e47c47b394dc52). Its conclusions are not needed here.

At revision `c53a340ca6216b5cb7eb74434019b77f83303cca`, the H36 and
H37 models used the smaller allowance. Neither enters the H34 proof.
To reproduce the following historical diagnostics, use a checkout of
[b737eea](https://github.com/Drefetr/open-math-agents/commit/b737eeaf43bbb2e8e0c8fde13022fdd409b04696) and run
`python3 -B order67_unified_interval/by_high/H34/Exposure.py`.

* [H36](https://github.com/Drefetr/open-math-agents/blob/c53a340ca6216b5cb7eb74434019b77f83303cca/order67_unified_interval/by_high/H36/Incidence.py) used the row in 135 of 184 prices.
  Even granting the earlier caps, all eleven final prices with nonzero
  weight lose strict separation both with $hR$ and with that weight
  set to zero. For example, at $(X,K)=(95,7)$ the price gives
  $B\le-55$ originally and $B\le42$ with $hR$, which does not improve
  the incoming $B\le9$.
* [H37](https://github.com/Drefetr/open-math-agents/blob/c53a340ca6216b5cb7eb74434019b77f83303cca/order67_unified_interval/by_high/H37/Contact.py) had a nonzero weight at $(r,m)=(2,13)$.
  Its affected eliminations required separate justification.

These historical tests concern the cited certificates. They establish
no feasibility claim at either count.
