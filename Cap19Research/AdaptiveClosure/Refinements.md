# What the walk now retains

## Common terminal set

Let $S$ be the initial live set of size $s$. Write $F$ for the final remainder and $D=V\setminus F$ for the $j=k+1$ erasures, including the terminal choice. A label $\mathcal P(y)$ on $y\in D$ is the actual remaining set immediately before deleting $y$. This is the function called `D` in [Selection.lean](lean/Selection.lean). It is immaterial on vertices never erased.

The new `Route` in [Trace19.lean](lean/Trace19.lean) keeps the terminal set fixed throughout the induction. Its projection `Route.paid` gives the previous paid trace. A failed first attempt makes no deletion. In either stopping branch there are $q$ live vertices before deleting the last one. The last choice may maximise payment instead of score.

Let $I=V\setminus S$. The root row of $y$ has total marked and bare degrees $z,b$ and marked and bare degrees $w,a$ into $S$. Define

$$
 u(y)=2(b-a)+z-w,\qquad U=\sum_{y\in D}u(y).
$$

Every deletion is initially live. Thus $I\subseteq F$. At a vertex of $I$ the two comparison sides together count each remaining bare edge twice and each remaining marked edge once. The missing width is the same weighted cut from $I$ to $D$. Transposing gives $U=W_I-D_0$, where $W_I$ is initial width on $I$ and $D_0$ is the combined terminal degree sum there. See `walk_inactive_load` in [InactiveLoad.lean](lean/InactiveLoad.lean). No assumption about the absence of marked contacts is needed.

Write $P$ for actual payment, $\gamma$ for credit, $W$ for total width, $D_1$ for the combined terminal degree sum on $F\cap S$ and $\Delta A$ for the drop in load on the original active group. [LoadLedger.lean](lean/LoadLedger.lean) gives

$$
 P_* = W-D_0-D_1=P+2\gamma,\qquad \Delta A=P_*-U .
$$

The untagged degree price can have either sign. In the supplied 61 directions 50 inactive prices are strictly negative. An upper bound on $U$ alone would lose the equality used in [Balance147.lean](lean/Balance147.lean).

## A cap-dependent family of four cuts

Fix a K₄-free host of literal cap $C\ge8$, witness order floor $q\ge2$ and excess floor $\beta\ge8$. Let $L=\beta+8k$, $g=s-q-k$. Write $x=w-8$, $h=b-a$, and record $e_y$ and $B_y$, the current live marked excess and remaining bare degree at deletion. The score is $H_y=3e_y+2B_y-2(C-8)$. Its maximum over the current live set decreases weakly.

For any integer $r$ above the maximum just before the last deletion, the nonterminal rows with $H_y\ge r$ form a prefix $A$. Let $B$ denote the **other nonterminal choices**, excluding the last deletion. Put

$$
\begin{aligned}
 \Delta&=(C-8)\lfloor g/11\rfloor+(C-\beta)_+\lfloor g/(q-1)\rfloor,\\
 u_r&=\max(0,\min(x,\lfloor(r-1+2(C-8-h))/3\rfloor)),\\
 d_r&=\min(x,\max(0,\lfloor(3x+2b-2(C-8)-r+3)/3\rfloor)),\\
 c_r&=8|A|+\sum_{S\setminus A}u_r,\qquad
 t_r=8|A|+\sum_{S\setminus A}(x-d_r)+\sum_A a.
\end{aligned}
$$

For **both** $v=c_r$ and $v=t_r$, [SeriesPrice.lean](lean/SeriesPrice.lean) proves

$$
 v\ge L,\qquad v-2\sum_{y\in B} e_y\ge L-\Delta .
$$

`Series.threshold` identifies the prefix using the same time labels at all thresholds. [PrefixEnergy.lean](lean/PrefixEnergy.lean) supplies the two upper bounds for the energy at its end. `Series.suffix_price` charges every subsequent nonterminal step $8+2e_y$. A step losing at least twelve live vertices can save at most $C-8$, with a further $(C-\beta)_+$ allowed when a whole witness is lost. The two counts consume at least $11$ and $q-1$ extra positions respectively, and each is bounded using the same slack $g$. The charge of eight per step is unconditional. These facts give the four inequalities by addition. For the order-147 calculation [Suffix147.lean](lean/Suffix147.lean) specialises them at $(C,q,\beta)=(19,20,16)$.

This theorem generates valid inequalities for other parameter values. It does not guarantee separating prices for other orders. The order-147 prices combine the label constraints with the comparison and host inputs in [Trajectory.md](Trajectory.md).

## Independent payment refinements

These results also work when using schedules instead of pricing the actual time labels.

* [BudgetTouch.lean](lean/BudgetTouch.lean) prices a high prefix and its disjoint complement in the erased set. Every erased row consumes the inactive budget. Only a prefix member pays the prefix price.
* [Capacity.lean](lean/Capacity.lean) bounds both the number and total excess of eligible live vertices by their initial rows. [ReserveSurvivors.lean](lean/ReserveSurvivors.lean) prices $j$ erasures disjointly from $q-1$ survivors. The latter constrain all previous maximum scores and the final payment.
* [FlightCost.lean](lean/FlightCost.lean) uses the evenness of the energy drop to reprice successive suffixes. [RoutePrices.lean](lean/RoutePrices.lean) combines capacity, budget and survivor arguments on one route.
* [JointLoss.lean](lean/JointLoss.lean) sharpens the drop for exactly twelve lost vertices to at least $2e$ by the K₄-free Turán bound. A twelve-vertex split, a larger split and a whole loss consume respectively $11,12,q-1$ extra positions in the disjoint count. Relative to $8+2e$ their savings are bounded by $\min(8,x-x\bmod2)$, $x-x\bmod2$ and $2x-(\beta+\beta\bmod2-8)$ using the root excess $x$.
* [JointPayment.lean](lean/JointPayment.lean) charges a separate price for each loss class and the largest positive uncovered cost once per root row. If the resulting total is at most $J$ for each admissible triple of counts, the selected scores have floors $R_i$, and the last payment plus twice its energy surplus covers $16+4d$, then

$$
 P\ge16+4d+2\left((2C-8)k+\sum_{i<k}R_i-(E-\beta-8k)-J\right).
$$

* [CoupledLoad.lean](lean/CoupledLoad.lean) and [LoadLedger.lean](lean/LoadLedger.lean) give $16j+2\sum_{i<k} e_i+2\Delta_{\rm bare}\le P_*-2U$ for the actual choices, or for certified lower bounds in their place. Here $\Delta_{\rm bare}$ is the decrease in directed internal bare mass on the surviving part of $S$. [RouteMean.lean](lean/RouteMean.lean) gives a separate mean-score recurrence whose right-hand side in `Ledger.mean` uses $3P_*-4U-32j-4\Delta_{\rm bare}$ and the initial reserve.

## Regressions with the old witness floor

[refined19.py](refined19.py) holds $q=19$ fixed. The two `pair` files pass the earlier optional arithmetic tests. Five profiles have a root score of 11 and $k>0$, so the first selected excess is at least 11. The coupled inequality already fails with $\Delta_{\rm bare}$ replaced by zero.

| Profile | $16j+22$ | $P_*-2U$ |
|---|---:|---:|
| integer59, pair59 | 326 | 304 |
| integer61 | 326 | 306 |
| integer62 | 342 | 324 |
| pair60 | 342 | 320 |

For `integer70` the two capacity sums are 132 and 87, and only 13 rows are eligible at score $-11$. Thus the first 9, next 6 and last 8 nonterminal maxima are at least $-1,-4,-10$ respectively. Their sum is at least $-113$. Prices $(8,10,14)$ cover the three loss classes with zero supplement and total charge at most 20. The payment is at least $16+2(30\cdot23-113-70-20)=990$ against $942$ available. [Route147.lean](lean/Route147.lean) proves `exclude_low_drop` and `exclude70` from the corresponding row hypotheses. The histograms are arithmetic examples with no assertion of graph realizability.
