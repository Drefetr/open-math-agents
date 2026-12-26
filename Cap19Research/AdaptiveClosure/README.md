# Erdős 151 · Literal cap 19 at order 147

**Every K₄-free graph on at least 147 vertices has a safe set of size at least 20.** The Lean statement is `Erdos151.Cap19.twenty` in [Endpoint147.lean](lean/Endpoint147.lean). The proof excludes literal cap 19 at exactly 147, then applies hereditary restriction. It makes no assumption on $H(147)$ and does not settle the full Ramsey-dependent target or unrestricted Erdős 151.

## Verification boundary

* [Gate147.lean](lean/Gate147.lean) proves `no_cap19_of_covered` and `twenty_of_check`. The graph reduction, checker soundness and consequence of a successful check depend only on `propext`, `Classical.choice` and `Quot.sound`.
* [Compute147.lean](lean/Compute147.lean) evaluates **one closed Boolean** by `native_decide`. [Endpoint147.lean](lean/Endpoint147.lean) inherits the resulting compiler axiom. The finite calculation therefore requires trust in the Lean compiler. Replaying compiled declarations with `leanchecker` does not remove that dependency.
* [trajectory.py](trajectory.py) independently replays the integer separation from [prices147.json](prices147.json). For the 8,256 support/length pairs and 31 preterminal peaks, the smallest of the best scaled margins is **27,514** at $(s,k,m)=(33,13,-10)$. The Lean checker needs only strict positivity. It does not use the Python margin, the optimizer or any input about realizability of degree profiles.

The extension uses [Lean134 at 38b903d](https://github.com/Drefetr/open-math-agents/tree/38b903d96aa085e736b9d441e23d24f4854093d2/Cap18Research/Lean134) as an unchanged standalone dependency. Neither project has been added to the main Lean import graph.

## Why the prices close

[Trajectory.md](Trajectory.md) gives the calculation. Every nonterminal choice maximises a score that decreases weakly along the walk. Record both current degrees at the moment of deletion. For any threshold above the maximum just before the terminal step, the recorded scores determine exactly which choices form the prefix before the first failure. The capacity and contact inequalities bound the energy left after this prefix. The later choices must still be paid for. A single assignment of labels must satisfy every such test and both terminal comparisons.

| Step | Lean entry points |
|---|---|
| Raise the intrinsic witness order from 19 to 20, keeping excess 16 | [Intrinsic20.lean](lean/Intrinsic20.lean) · `intrinsic20` |
| Produce one walk and label the deletions with the actual remaining sets | [Route147.lean](lean/Route147.lean) · `necessary_route147`, [Selection.lean](lean/Selection.lean) · `Route.record`, `Series.threshold` |
| Match erased load to untagged terminal degrees, counting marked and bare contacts | [InactiveLoad.lean](lean/InactiveLoad.lean) · `walk_inactive_load`, [Terminal147.lean](lean/Terminal147.lean) · `terminal147` |
| Couple the survivor count, the last maximum and the actual degrees | [Peak147.lean](lean/Peak147.lean) · `Series.peak147`, `Series.labels147` |
| Price the same prefix and suffix for every threshold | [PrefixEnergy.lean](lean/PrefixEnergy.lean), [SeriesPrice.lean](lean/SeriesPrice.lean) · `Series.threshold_price`, [CutPrice.lean](lean/CutPrice.lean) · `cuts147` |
| Certify host contact and terminal edge inequalities | [Host147.lean](lean/Host147.lean) · `covers19`, `host147_actual`, [HostPrice.lean](lean/HostPrice.lean), [TerminalPrice.lean](lean/TerminalPrice.lean) |
| Compare the price lower bound with the six row maxima | [Balance147.lean](lean/Balance147.lean) · `balance147`, [GroupPrice.lean](lean/GroupPrice.lean) · `group_bound147` |
| Validate every admissible row and cover the full grid | [Bid147.lean](lean/Bid147.lean) · `Bid.fits`, [Grid147.lean](lean/Grid147.lean) · `Grid147.sound`, [Bids147.lean](lean/Bids147.lean) |

## Reusable payment bounds

[Refinements.md](Refinements.md) describes the general prefix and suffix prices, survivor reservations, loss counters and six regression profiles. The trajectory certificate uses a conservative two-counter bound. The stronger joint loss and mean bounds are independently usable and are unnecessary for this certificate. The price data, host repair bill and comparison floors still depend on the endpoint.

## Earlier untouched-vertex theorem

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

## Earlier bounds at the order-19 witness floor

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

## Earlier numerical examples

* `exclude83` uses $s=83,k=29,E=280$. With $r=3,t=7,z=0$ the unit price is 83 against 80. The forced surplus is 33 against 32.
* `exclude57` uses $s=57,k=19,E=200$ and a weighted price above 36. The previous adjusted fractional example passes the unit cuts. At $r=4,t=5,z=-7$ its weighted price is $5664899/124620>36$, forcing 36 against 32. The price evaluation on the example is in Python.
* [Integer19.md](Integer19.md) documents four integral obstructions to the projected tests, including **all** positive untouched thresholds and offsets, both source-local incidence directions and the computed signed schedule. At $s=59,k=18$ the order-19 witness floor gives payment at least 678 against 728 available. Additional paper tests raise the bound to 734. No graph or actual adaptive trace is asserted for any histogram.
* [Arithmetic.txt](Arithmetic.txt) records both $q=19$ and a sensitivity run at $q=21$. The latter has no role in the Lean application. A failed sufficient certificate is compatible with the conjecture.

## Reproduction

Run from this directory with Python 3.10 or later and assertions enabled. The first two commands use the standard library. The full grid replay uses NumPy. SciPy is optional for finding new prices.

```sh
python3 -B replay19.py
python3 -B refined19.py
python3 -B trajectory.py
python3 -B audit147.py
```

For Lean, start at the repository root with Lean 4.33.1 and the pinned Mathlib. In a fresh checkout, prepare and build the standalone dependency first.

```sh
extension="$PWD/Cap19Research/AdaptiveClosure"
python3 Cap18Research/Lean134/prepare.py
cd Cap18Research/Lean134/project
lake update
lake exe cache get
lake env python3 rebuild.py
python3 -B ReplayPrices19.py
lake env python3 "$extension/verify.py" --deps "$PWD/build" --replay --endpoint
```

With the matching Lean134 modules and Mathlib already available, run `python3 -B verify.py --deps /path/to/Lean134/project/build --replay --endpoint` from this directory. Omitting `--endpoint` stops after the standard-axiom reduction and checker. The endpoint performs a much longer computation. The audit checks that the Lean data are exactly the output of [encode147.py](encode147.py) and rejects any extra axiom beyond those identified above.

[Verification.txt](Verification.txt) records the structural build and replay. [EndpointVerification.txt](EndpointVerification.txt) records the finite calculation and its consequences. [Regression.txt](Regression.txt) gives the independent numerical results.
