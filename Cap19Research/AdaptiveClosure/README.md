# Erdős 151 · Untouched vertices in adaptive deletion

**The untouched-vertex inequality is verified in Lean. Literal cap 19 at order 147 remains open.** The new inequality and its weighted version hold on the same walk as the adaptive payment bound. The earlier arithmetic examples at 19/147 are removed. Four new integral histograms pass the projected inequalities. Stronger arguments on paper eliminate these examples, with no exhaustive closure over hosts or deletion histories.

This standalone extension uses [Lean134 at 38b903d](https://github.com/Drefetr/open-math-agents/tree/38b903d96aa085e736b9d441e23d24f4854093d2/Cap18Research/Lean134) as an unchanged dependency. The main project's import graph and the verified cap-18 result are unchanged. No value of the actual Ramsey function $H(147)$ is assumed.

## The general theorem

Fix a K₄-free host of order $n$ and literal safe-set cap $C\ge8$. A safe set contains neither a triangle nor an edge bare in the ambient graph. Assume the ambient marked graph is noncolourable, and every minimal noncolourable witness has order at least $q\ge2$ and excess at least $\beta\ge8$. Excess means twice the number of edges minus eight times the support size. Take the initial live set $S$ to be the union of witness supports. Write $s=|S|$, $E$ for the initial live marked excess and $M$ for the initial reserve.

[Untouched.lean](lean/Untouched.lean) proves `Erdos151.Adaptive.adaptive_walk_untouched`. It returns a terminal colourable restriction after $k+1$ deletions, a trace, payment $P$ and all the following bounds simultaneously.

$$
s\ge k+q,\qquad \sigma=E-\beta-8k\ge0,\qquad
\operatorname{payment}(C,q,\beta,s,k)\le(k+q)P+2(k+1)M+2(q-1)E .
$$

On a root active row let $w$ be the marked degree into $S$, $b$ the total bare degree and $a$ the bare degree into $S$. Put $e=w-8$ and $H_0=3w+2b-2C-8$. This local score is unrelated to the Ramsey function. For an integer $r\ge1$ put $X_r=\{y\in S:H_0(y)\ge r\}$. Choose either $d_y=1$ or $d_y=\lfloor(H_0(y)-r+3)/3\rfloor$ on this set. Define $g=s-q-k$. For **every** $1\le t\le k$ and integer $z\ge-8$, at least one of the following holds.

$$
2rt-r\min(t,\lfloor g/11\rfloor)
 -(r-\beta+8)_+\min(t,\lfloor g/(q-1)\rfloor)\le\sigma,
$$

$$
\sum_{y\in X_r}\left[d_y-(a_y+d_y-e_y-z)_+\right]
 \le\sigma+(8+z)(t-1).
$$

The positive part is taken separately on each row. The two alternatives form a disjunction. The terminal step is excluded from $t$.

**Uniform corollary.** `Untouched.uniform` recovers the original version. Suppose all active rows have $w\ge w_{\min}$, $a\le a_{\max}$ and $3w+2b\ge2C+8+r$. For $1\le r\le\beta-8$ choose the unit weight and $z=\max(-8,9+a_{\max}-w_{\min})$. Then

$$
s>\sigma+\max(0,17+a_{\max}-w_{\min})(t-1)
\quad\Longrightarrow\quad
2rt-r\min(t,\lfloor g/11\rfloor)\le\sigma .
$$

**Proof idea.** At each nonterminal step the chosen vertex maximises the current score on the live set. A high row that still lives but falls below the threshold must have lost at least $d_y$ contacts, since a marked contact costs three score units and a bare contact two. A row that ceases to live can pay $d_y$ out of its initial excess. The energy identity pays the lost excess and the marked crossing edges exactly. Bare losses are charged to the actual deletions, which lie in $X_r$ until the first failure. Pricing their individual contributions by $z$ plus a positive part gives the second inequality if a failure occurs before $t$. Otherwise the first $t$ choices have excess at least $r$. The small-loss bound gives a surplus of $2r$ per choice, with separate discounts for losing at least twelve live vertices and losing an entire witness. This gives the first inequality. [Variable.md](Variable.md) derives the signed, time-dependent version, suffix iteration and payment bound.

## What Lean establishes at 147

| File and declaration | Conclusion |
|---|---|
| [Trace19.lean](lean/Trace19.lean) · `adaptive_walk_trace` | Records the minimising choices and both terminal rules in the original recursive payment argument. The failed first trial costs no deletion. |
| [Touch.lean](lean/Touch.lean) · `touch_bound` and [WeightedTouch.lean](lean/WeightedTouch.lean) · `weighted_touch_bound` | Price one failed threshold after an arbitrary prefix. |
| [Prefix19.lean](lean/Prefix19.lean) · `Trace.prefix_or` | Counts both losses and either pays the prefix or locates the first failure. |
| [VariableCost.lean](lean/VariableCost.lean) and [Schedule.lean](lean/Schedule.lean) | `Forecast.scored`, `Scored.schedule`, `Schedule.cost` and `Schedule.forecast` turn root prices into a sequence of score and excess bounds. |
| [Revenue.lean](lean/Revenue.lean) · `Scored.payment_from_last` | Lower-bounds the actual payment using the scores. `LastFloor.of_few` exploits the two stopping rules and the $q$-th smallest exterior bare degree. |
| [BareLoad.lean](lean/BareLoad.lean) and [Terminal.lean](lean/Terminal.lean) | `walk_bare_price` and `signed_terminal` allow a negative ordinary coefficient with nonnegative tagged coefficient and nonnegative sum. Both retain the credit needed for cancellation. |
| [Comparison19.lean](lean/Comparison19.lean) · `Erdos151.Cap19.no_colourable147` | A marked-colourable host of cap 19 on 147 vertices is impossible. The degree deficiency minimum is 19. Lean checks the packed cap-18 child floors. |
| [Order147.lean](lean/Order147.lean) · `necessary147` and `price147` | Every hypothetical capped K₄-free host gives these walk conditions with $(q,\beta)=(19,16)$ by `Cap18.project_intrinsic16`. Either valid payment floor can be used with the terminal comparison. |

The priced terminal theorem takes two integer supporting lines as hypotheses. There is no assertion that useful lines exist for all inputs. The graph results are standalone Lean theorems. The computations selecting thresholds, profiles and prices are separate exact arithmetic.

## Numerical decision

* `exclude83` uses $s=83,k=29,E=280$. With $r=3,t=7,z=0$ the unit price is 83 against 80. The forced surplus is 33 against 32.
* `exclude57` uses $s=57,k=19,E=200$ and a weighted price above 36. The previous adjusted fractional example passes the unit cuts. At $r=4,t=5,z=-7$ its weighted price is $5664899/124620>36$, forcing 36 against 32. The price evaluation on the example is in Python.
* [Integer19.md](Integer19.md) documents four new integral obstructions to the projected tests, including **all** positive untouched thresholds and offsets, both source-local incidence directions and the computed signed schedule. At $s=59,k=18$ the order-19 witness floor gives payment at least 678 against 728 available. Additional paper tests raise the bound to 734. No graph or actual adaptive trace is asserted for any histogram.
* [Arithmetic.txt](Arithmetic.txt) records both $q=19$ and a sensitivity run at $q=21$. The latter has no role in the Lean application. A failed sufficient certificate is compatible with the conjecture.

**Next lemma.** Retain the final erased set on the paid trace and prove the inactive-load identity $D_0+\sum_{x\ \mathrm{erased}}(2(b_x-a_x)+z_x-w_x)=W_{\rm inactive}$, where $z_x$ here denotes marked degree. Use `sides_active_load` on the inactive set and transpose the lost contacts. This ties every prefix to the same terminal comparison. It would justify the deletion budget and the survivor reservation argument in [Integer19.md](Integer19.md). At $s=70,k=23$ the budget alone raises the minimum-exterior schedule from 898 to 948 against 942 available. An exhaustive feasibility proof would still be needed.

## Reproduction

For the arithmetic, use Python 3.10 or later with assertions enabled. No solver, NumPy or Lean installation is required.

```sh
cd Cap19Research/AdaptiveClosure
python3 -B replay19.py
python3 -B variable.py --host-only --no-parity --max-excess --peak integer59.json
```

For the Lean audit, start at the repository root with the Lean134 toolchain (Lean 4.33.1) and pinned Mathlib. In a fresh checkout prepare and build the dependency project first.

```sh
extension="$PWD/Cap19Research/AdaptiveClosure"
python3 Cap18Research/Lean134/prepare.py
cd Cap18Research/Lean134/project
lake update
lake exe cache get
lake env python3 rebuild.py
python3 -B ReplayPrices19.py
lake env python3 "$extension/verify.py" --deps "$PWD/build" --replay
```

With matching compiled Lean134 modules and Mathlib already on the environment search path, just run `python3 -B verify.py --deps /path/to/Lean134/project/build --replay` from this directory. [Verification.txt](Verification.txt) records a clean compilation of the twelve extension modules with prebuilt Lean134 dependencies and a separate `leanchecker` replay of each. Only `propext`, `Classical.choice` and `Quot.sound` appear in the axiom reports. The main repository build was outside this check.
