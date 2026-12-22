# Closing the fifteen cells left by the order-33 theorem

This is a separate route from the [Round 5 Trial masks](../../inactive_recurrence/round5/Trial.json.gz) to the exclusion of reduced $H=34$. It uses neither the H35 incidence model nor a collision rebate. It shares the earlier graph and catalogue inputs and the argument through Trial.

At all 140 surviving $(e,c,D,X)$ choices, $a=33$ and $E\le e\le22$. Every individual witness spans. Indeed, if it omitted $s$ actives, then $1\le s\le8$ by the imported order floor 25. The excess floor 16 on the witness, minimum degree eight on all omitted actives in the union, and the $K_4$-free edge bound on those actives would give $E\ge16+8s-2\lfloor s^2/3\rfloor\ge24$. The [order-33 theorem](Path33.md) now gives $22\le F\le E\le e$. This eliminates 125 choices. Exactly $(e,c,D)=(22,0,22)$ with $83\le X\le97$ remains. Here there is no mixed high or inactive low and the degree slack is zero.

Use the [Round 5 refinement](../../inactive_recurrence/round5/README.md) at these fixed values. Initially the internal bare count $B$ is at most 27 by the preceding unmixed price chain. The active width is $18\cdot33-22=572$ and the pure width is at most $18\cdot34+2X$, hence $W\le1184+2X$. Use these bounds separately on each interval below.

| $X$ | Initial $W$ cap | Prices | Final $B$ upper bound |
|---|---:|---:|---:|
| 83–93 | 1370 | 9 | −255 |
| 94–95 | 1374 | 4 | −16 |
| 96–97 | 1378 | 4 | −29 |

The [integer verifier](Path33End.py) checks that the intervals partition the actual masks. In each [price chain](Path33End.json.gz) the multiplier of the row named `inc` is exactly zero. The multiplier of the equality for $X$ is nonpositive, so evaluating its right side at the smallest $X$ gives an upper bound throughout the interval. All other fixed right sides agree. Independently use the largest width cap in that interval. Each step bounds either the even width or $2B$ by the [integer dual calculation](../../inactive_recurrence/round5/Verify.py) with the same rounding correction. Rebuild the columns with the improved caps before the next step. All three chains contradict $B\ge0$.

After the earlier stages through Trial, run the following from this directory with Python 3.11+ and assertions enabled.

```sh
python3 -B Path33.py
python3 -B Path33End.py
```

Only the first command needs a C++17 compiler for seed regeneration. These checks and the graph arguments are outside Lean.
