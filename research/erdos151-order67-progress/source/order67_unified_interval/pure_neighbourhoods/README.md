# Pure neighbourhoods at order 67

A bare edge belongs to no triangle. A safe set contains neither a bare edge nor a triangle. Assume a $K_4$-free graph on 67 vertices with no safe fourteen. Write $b,h,d$ for bare, marked and total degree. High means $b\ge6$, pure means $h=0$.

**Local result.** Every pure thirteen has at most four low neighbours. Its 53 outsiders need at least 99 bare contacts even when each outsider is credited at most three. [AnchorDemand](AnchorDemand.md) includes the stronger bound with low neighbours, repeated contacts and clipping losses. This part uses no critical-order assumption.

[Pairs](Pairs.md) treats adjacency and nonadjacency for all ten degree pairs. [CrossEdges](CrossEdges.md) strengthens the matching count by switching positions in the two neighbourhoods. Two nonadjacent thirteens with one common anchor require at least **15** bare cross edges, rising to **16** when that anchor is low. The proofs also give a family second-moment test.

## Bounds in the reduced interval

For the rest assume the [signed, saturated noncolourable reduction](../integration/MiddleAudit.md), $33\le H\le43$ and the project's embedded critical, density, degree-nine deletion and comparison results linked in [Width](Width.md). In particular the calculation uses [minimum order 24](../critical_transfer/README.md) and the [106-edge floor](../critical_transfer/Frontier.md) at order 24. Counts are taken after reduction. Here $b\ge9$ implies purity. Use $n_i=|\{v:b_v=i\}|$, $N=n_{13}$ and
$$
 X=n_{10}+2n_{11}+3n_{12}+4N,\qquad Y=n_{11}+2n_{12}+3N .
$$

[Width](Width.md) proves $Y\ge24$, hence there are at least eight contributors above degree ten and $X\ge32$. This excludes the all-ten family, even with arbitrarily many tens, and all cases in which just two vertices contribute to $X$. This proof is independent of the larger selection computations. [Families](Families.md) bounds $N$, $X$ and the degree counts from above using the same bare incidences simultaneously at the different roots.

Each column is a necessary bound. The two columns headed “at cap” assume $N$ equals the listed upper bound on $N$. The last column assumes the union of all minimal obstruction supports has order 24. It holds for any permitted excess at that order.

| $H$ | $Y$ min | $n_{10}$ max | $N$ max | $X$ max | $n_{12}+2N$ max | $n_{12}$ max at cap | $X$ max at cap | $X$ max at order 24 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 33 | 26 | 24 | 15 | 98 | 36 | 1 | 89 | 94 |
| 34 | 25 | 25 | 16 | 102 | 38 | 1 | 93 | 98 |
| 35 | 24 | 27 | 17 | 106 | 40 | 1 | 97 | 103 |
| 36 | 24 | 28 | 17 | 112 | 42 | 4 | 102 | 108 |
| 37 | 24 | 29 | 18 | 116 | 44 | 3 | 104 | 112 |
| 38 | 26 | 29 | 19 | 121 | 46 | 2 | 106 | 117 |
| 39 | 26 | 30 | 20 | 127 | 49 | 0 | 103 | 123 |
| 40 | 26 | 31 | 21 | 132 | 52 | 2 | 111 | 128 |
| 41 | 28 | 31 | 22 | 137 | 55 | 2 | 117 | 133 |
| 42 | 30 | 32 | 23 | 141 | 57 | 4 | 121 | 137 |
| 43 | 32 | 32 | 21 | 141 | 55 | 2 | 112 | 141 |

For example at $H=39$, twenty thirteens preclude any twelve and permit at most eleven elevens. At $H=33$ the additional joint bound is $n_{12}+N\le32$. In general with $U$ any listed or conditional upper bound on $X$ one has
$$
 n_{11}\le\min\left(H-n_{10}-n_{12}-N,\left\lfloor\frac{U-n_{10}-3n_{12}-4N}{2}\right\rfloor\right).
$$
The upper bounds do not cross the stated interval-wide minima. No value of $H$ or individual degree pair inside an unrestricted larger family is excluded here. None of the retained profiles is claimed to be realisable.

## Replaying and integrating

Run the following in this directory with Python 3.9 or newer and assertions enabled.

```sh
python3 -B AnchorDemand.py
python3 -B Width.py
python3 -B Check.py
```

Only the optional search in `Discover.py` needs NumPy and SciPy. The integer checker covers all 429 choices of $H,N$ including zero thirteens. This is a computer-assisted argument with graph proofs in the notes and imported inputs as identified there. It has no new Lean formalisation.

For Agents 4 and 6, [Interface](Interface.md) gives the local inequalities. The following calls use the union $R$ of minimal noncolourable **edge sets**, its support order $a$, its excess $E=2|E(R)|-8a$, and $r=67-H-a$. The induced marked graph on this support can have higher excess.

```python
from Check import by_count, conditional, state
from Families import baseline

assert max(by_count(33, 24, 20)) == 14
assert conditional(33, 34, 44, 0) == 80
assert state(39, 20, *baseline(39)) == (103, 0, 31, 11)
```

The function `by_count` returns the bounds indexed by surviving $N$. For $a=24$ their maximum $N$ in increasing order of $H$ is 14, 15, 15, 16, 17, 17, 19, 19, 20, 21, 21. These refinements use the [ambient edge limits](../inactive_recurrence/Interface.md). The function `conditional` returns an upper bound on $X$ or `None` for an excluded state. The function `state` fixes $N$ and returns upper bounds in order on $X,n_{12},n_{11}+n_{12}+n_{13},n_{11}$, or `None`. Pass the actual support order as the optional last argument to `state` for a stronger active incidence test. Use $E$ or a valid lower bound for it, and an upper bound on twice the count of bare low-low edges, at least as strong as the two baseline inputs.
