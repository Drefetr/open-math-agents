# Earlier projected tests at literal cap 19 and order 147

**Historical scope.** This note records the earlier tests and their proof status at revision `a4dff0f`. See [Refinements.md](Refinements.md) for the subsequent Lean proofs and [Trajectory.md](Trajectory.md) for the complete price calculation.

The four files `integer70.json`, `integer62.json`, `integer61.json` and `integer59.json` are **integer solutions of a relaxation**. None specifies a graph or a walk. Mixed integer search was used for discovery. Run `python3 -B integer19.py` to check the results with integer and rational arithmetic, without a solver.

## What is checked

A host row $(l,z,b,a,w)$ gives active status, total marked and bare degrees, and bare and marked degrees into the initial active set $S$. Terminal rows $(l,d)$ give the surviving active tag and the degree in one comparison side. The multiplicities aggregate both sides. Each listed count is even so it can be split equally across the sides. Values of $q=21$ are sensitivity tests only. The standalone order-147 Lean application uses $q=19$ and $\beta=16$.

The script checks row legality, the two cancelling flows, the reserve, excess, triangle and contact inequalities in `cert.terms`, and both directions of the four-channel source-local incidence bound. The offset check in `profile_check.one_direction` is exact. Expand the sum of positive parts on the demand side as the maximum over subsets of source types. For each fixed subset, the best price in each independent channel is obtained by taking the highest-valued supply up to its request, splitting the last quantity if necessary. Indeed, for request $a$, entries $v_i$ with masses $n_i$ and a price $p$, the minimum of $ap+\sum n_i(v_i-p)_+$ occurs at a marginal value. Flow balance supplies enough entries. The check considers all subsets, including the empty one. Reversing the target set exchanges $l$ with $1-l$, $a$ with $b-a$, and $w$ with $z-w$.

Write $D_0,D_1$ for the sums of untagged and tagged terminal degrees, $W$ for host width, $A$ for the initial load on $S$, $M$ for reserve, $E$ for excess and $j=k+1$. The maximum allowed payment from total width is $P_*=W-D_0-D_1$ after dropping nonnegative credit. The tests verify

$$
(k+q)P_*+2jM+2(q-1)E \ge \operatorname{payment}(19,q,16,s,k),
\qquad 2D_1+P_*+16j+2B_j\le 2A,
$$

where $B_j$ is the sum of the $j$ smallest $a$ values. Here $A=\sum_{l=1}(z+2b)$, with multiplicities. This accounts for all clipped bare prices, including the signed combination in `signed_terminal`. Both sides have nonpositive summed deficiency using the ordinary child floors. The terminal histograms therefore meet the degree-line tests. The few parity checks and inactive degree intervals leave the actual adjacency relations unspecified.

## Results at the intrinsic floors

The first payment column uses the signed schedule, the largest initial excess and the terminal rule `LastFloor.of_few`. The Python values are separate arithmetic checks of inequalities proved in Lean. The next columns use **additional paper arguments**. The available column is $P_*$. Strict excess over it rules out a profile.

| $s,k$ | $\sigma$ | Scaled slack in original payment | Schedule with terminal peak | Inactive budget | Live capacity | Joint discount | Reserved survivors | With terminal peak | Available |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 70,23 | 70 | 2731 | 918 | 948 | 1082 | 1086 | 1094 | 1114 | 942 |
| 62,19 | 80 | 2201 | 736 | 724 | 756 | 770 | 770 | 782 | 768 |
| 61,18 | 86 | 1929 | 656 | 646 | 678 | 688 | 726 | 750 | 702 |
| 59,18 | 80 | 2082 | 678 | 666 | 700 | 710 | 714 | 734 | 728 |

The inactive-budget column restarts with the minimum exterior degree at the last step. Subsequent paper columns accumulate refinements, with the stronger terminal rule restored in the last one. See [Variable.md](Variable.md) for the budget proof, signed schedule, assignment check and optional parity improvements. All four examples pass every positive unit and weighted untouched disjunction, including the continuous offset family, and the displayed root schedule. The paper refinements together remove these four examples. Neither fact decides feasibility for other histograms.

## Additional deductions on paper

**Live capacity.** At step $i$, suppose the current maximum score $H_i$ is at most $r$. Every live vertex retains bare degree at least $b-a$ and marked degree at most $w$. Its current excess is therefore at most

$$
u(r)=\min\left(w-8,\left\lfloor\frac{r+2(C-8-b+a)}{3}\right\rfloor\right).
$$

At most $s-i$ rows remain live. Among the largest $s-i$ bounds, at least $q+k-i$ must be nonnegative, and the positive parts must sum to at least $\beta+8(k-i)$ by the suffix floors. Raise each threshold to the least compatible integer. The actual chosen score is the current maximum.

**Joint discount.** For $q\ge12$ let $l$ count large split losses and $t$ count large whole-witness losses. Then $11l+(q-1)t\le s-q-k$ and $l+t\le k$. A split step with selected excess $e$ saves at most $e-(e\bmod2)$ from the nominal $2e$ charge since the energy difference is even. A whole loss saves at most $2e-2\lceil(\beta-8)/2\rceil$. Both expressions are nondecreasing in the selected vertex's initial excess. Vertices are distinct. For fixed counts, put the whole losses on the largest initial excesses and the split losses on the next largest. This maximises the bound since the difference of the two savings is nondecreasing. Maximise over the admissible counts. This replaces the independent discounts in the payment calculation. It does not alter the already certified recurrence.

**Reserved survivors.** In all four files there are no marked contacts to inactive vertices. Write $h=b-a$ and $U=\sum_{\rm inactive} b-D_0/2$. The full erased pool has $j$ vertices and total $h$ exactly $U$. At least $q-1$ vertices live before the last step and never erased must be disjoint from this pool. If all those survivors have $h\le h_0$, the cheapest possible erasures are obtained by reserving the largest $q-1$ eligible values and choosing the smallest $j$ remaining values. This follows by exchanging a smaller reserved value with a larger eligible one. If the minimum sum exceeds $U$, that cutoff is impossible. The least feasible cutoff $h_*$ forces one never-erased vertex with $h\ge h_*$. It was live at every nonterminal step by monotonicity. Hence every maximum is at least $2(h_*-C+8)$.

That vertex also survives to the last trial. Apply the terminal argument in [Variable.md](Variable.md) with $d=\min(6,h_*)$. The Lean lemma there has a universal hypothesis on the terminal set. The budget argument conditions on the actual terminal degrees and walk. Applying the argument along this particular walk is a paper deduction.

For example, at $s=59,k=18,q=19$ we have $E=240$, $M=512$, $W=4596$, $(D_0,D_1)=(2854,1014)$, $U=106$ and $h_*=5$. The joint saving is at most 20. After reserving survivors the score sum is $-91$. The resulting payment bound is
$16+20+2(30\cdot18-91-80-20)=734$, six above the available 728.

**A prescribed pool.** The optional `failing_choice` fixes 24 erased rows of the $s=70$ profile, with 66 internal marked and 19 internal bare edges. Their bare and marked sums are 119 and 337. The layer totals agree with $4(119-19)+2(337-66)=942$. Restricting distinct assignment to this pool requires spending at least 85 against $\sigma=70$. This test alone removes only that assignment of erased rows.
