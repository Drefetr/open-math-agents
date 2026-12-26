# Time-dependent thresholds on one adaptive walk

**Historical scope.** This note records the earlier tests and their proof status at revision `a4dff0f`. See [Refinements.md](Refinements.md) for the subsequent Lean proofs and [Trajectory.md](Trajectory.md) for the complete price calculation.

The basic test below uses only the initial active rows and the trace length.
It can be imposed alongside the comparison and payment inequalities on the
**same** profile. The graph-to-inequality steps are in the Lean files under
`lean/`. Choosing prices and evaluating the JSON data are separate finite
arithmetic checks in `variable.py`.

## Hypotheses and indexing

Assume a K4-free graph of literal cap $C\ge8$, an order floor $q\ge2$
and an excess floor $\beta\ge8$ for every witness. Work with one trace of
$k$ nonterminal adaptive choices from the full graph, as in `Trace19.lean`.
Both stopping branches leave at least $q$ live vertices and energy at
least $\beta$ immediately **before** the final deletion. Only the first
$k$ choices need maximise the score below. Their indices start at zero.

After $i$ such choices write $D_i$ for the erased vertices, $U_i$ for
the live vertices and $S=U_0$, $s=|S|$. The bare and marked relations
are fixed in the original host. At $y\in U_i$, let $w_i(y)$ count marked
neighbours in $U_i$, and $b_i(y)$ count bare neighbours outside $D_i$.
Put

$$
c=C-8,\qquad e_i(y)=w_i(y)-8,\qquad
H_i(y)=3e_i(y)+2b_i(y)-2c.
$$

Here $H_i$ is the negative of `adaptiveScore`. Live sets shrink, so the
scores of surviving vertices never increase. The degree and live
constraints give $0\le e_i\le c$ and $-2c\le H_i\le e_i$.
Use $E_i=\sum_{U_i} e_i$ and $\sigma=E_0-\beta-8k$.
The input row `(1,z,b,a,w)` records total marked degree $z$, initial
bare degree $b$, bare degree $a$ into $S$ and marked degree $w$ into $S$.

## Forcing a threshold

For a signed integer $r$ use the initial high set and clipped weights

$$
X_r=\{y\in S:H_0(y)\ge r\},\qquad
d_r(y)=\min\left(e_0(y),
\left\lfloor\frac{H_0(y)-r+3}{3}\right\rfloor\right)
\quad(y\in X_r).
$$

Suppose $D_i\subseteq X_r$ and the maximum current score is strictly
below $r$. A surviving vertex in $X_r$ must have lost at least $d_r$
contacts, since each loss decreases its score by at most three.
The exact energy identity gives

$$
E_0-E_i=\sum_{S\setminus U_i} e_0(y)
  + e_{\rm marked}(U_i,S\setminus U_i),
$$

where the second term counts crossing marked edges once. It covers all
lost marked contacts at survivors. Bare contacts lost there number at
most $\sum_{D_i}a(y)$. A vertex that ceased to be live has weight at
most its initial excess, by clipping. For explicitly erased vertices
we can subtract the unused part $e_0-d_r$ from the right hand side.
Consequently

$$
\sum_{X_r}d_r\le E_0-E_i+\sum_{D_i}(a+d_r-e_0).
$$

This is the counting argument behind `weighted_touch_bound`
(the Lean namespace throughout is `Erdos151.Adaptive`).

Let $f(i)$ be any previously established lower bound for
$E_i-\beta-8(k-i)$, initially zero. Let $\operatorname{Top}_i$ sum the
largest $i$ positive entries, padding with zeros. The following strict
inequality forces the next maximum to be at least $r$ whenever the earlier
choices lie in $X_r$.

$$
\sum_{X_r}d_r >
\sigma-f(i)+\operatorname{Top}_i\{8+a+d_r-e_0:y\in X_r\}.
\tag{1}
$$

Indeed $E_0-E_i\le8i+\sigma-f(i)$. For a multiset $B$ of integers,

$$
\operatorname{Top}_i(B)=\min_{u\in\mathbb Z_{\ge0}}
\left(iu+\sum_{b\in B}(b-u)_+\right).
$$

Each price upper bounds every choice of at most $i$ entries. Equality
holds at the first omitted positive value, or zero if none remains.
With rational row masses split the final slot if necessary. The same
formula holds, with a weighted sum on the right. Thus (1) uses the
`Trigger` price $z=u-8$ and retains the positive part **at each row**.

At each $0\le i<k$, take $r_i$ to be the greatest tested threshold
satisfying (1), always allowing $-2c$ and also the exact initial maximum
at $i=0$. The script tests every integer from $-2c$ through the initial
maximum. If $f$ is nonincreasing in $i$, the right side of (1) is
nondecreasing for each fixed $r$. Thus $r_i$ is nonincreasing, as checked
in the script. Inductively all earlier choices started in $X_{r_i}$, so
(1) applies. The chosen vertex $x_i$ has $H_i(x_i)\ge r_i$. Since its
initial bare degree upper bounds its current bare degree,

$$
e_i(x_i)\ge m_i=\max\left(0,\left\lceil
\frac{r_i+2(c-\max_{X_{r_i}}b)}{3}\right\rceil\right).
\tag{2}
$$

These are the `Trigger`, `RowFloor`, `Forecast.scored` and `Scored.schedule` steps of
`Schedule.lean`. The argument also works if fewer thresholds are tested.

## Pricing and iteration

Write $g=s-q-k\ge0$, $L=\min(k,\lfloor g/11\rfloor)$ and
$T=\min(k,\lfloor g/(q-1)\rfloor)$. Then

$$
\mathcal C(m)=2\sum_i m_i-
\operatorname{Top}_L(m)-
\operatorname{Top}_T\big((m_i-(\beta-8))_+\big)
\le\sigma.
\tag{3}
$$

By `excess_step` the ordinary step spends at least $8+2m_i$.
If at least twelve live vertices disappear it may save $m_i$.
If in that case a witness is lost entirely it may additionally save
$(m_i-(\beta-8))_+$. These cases consume at least $11$ and $q-1$ extra
live vertices respectively. Counting the two kinds independently gives
$L,T$. Summing down to the terminal floor proves (3). Applying the
top-sum formula to the two terms gives exactly `variableCost` with
nonnegative integer prices $u,v$, as used by `Schedule.cost`.

After $i$ choices at most $s-i$ vertices remain live. For the suffix
of length $k-i$ the same $g$ therefore bounds the available slack. Use
the same $L,T$, truncated to that length, and set

$$
f_{\rm new}(i)=\mathcal C((m_j)_{i\le j<k}).
$$

This is `Schedule.forecast`. Adding an entry $m$ increases the two
discounts by at most $2m$ altogether, hence $f_{\rm new}$ is nonincreasing
with the index. Raising an entry by one similarly increases total
discounts by at most two. Starting with `forecast_zero`, each round can
only raise thresholds, hence floors and forecasts. The finite threshold
lists stabilise. Every individual round is valid on its own. The script
stops as soon as it rejects a profile or the forecasts cease to change.
No existence of a self-consistent forecast is required.

## Payment from the score schedule

Let $h$ bound $e_0$ from above and let $d$ bound $b-a$ from below on the
active rows. The choices $h=c,d=0$ are always valid. Applying
`excess_step` with actual excess gives

$$
2\sum_{i<k}e_i(x_i)\le B=\sigma+hL+(h+8-\beta)_+T.
$$

Each nonterminal payment is $4b_i+2w_i=4C-16+2H_i-4e_i$.
The terminal choice is live and retains every bare neighbour outside $S$,
so pays at least $16+4d$ in either stopping branch. On a paid trace,

$$
P\ge (4C-16)k+2\sum_{i<k}r_i-2B+16+4d.
\tag{4}
$$

See `PaidTrace` and `Scored.payment` in `Trace19.lean` and `Revenue.lean`.
The script compares (4) with the global terminal inequality
$P\le\sum_{\rm host}(z+2b)-\sum_{\rm terminal}\deg$.
Terminal degrees count both comparison sides together. The comparison
retains the original payment bound as a separate condition, since (4)
can be weaker. Flags `--max-excess` and `--exterior` use the largest $e_0$
and smallest $b-a$ respectively. The host-only schedule with
`--no-parity` uses only the graph inequalities above.

### Terminal peak

The optional `--peak` uses `StopRule`, `LastFloor.of_peak`, `LastFloor.of_few`
and `Scored.payment_from_last`. The latter permits the last payment plus
$2(E_k-\beta)$ to cover $16+4d$. This is the same summation as (4), with
the terminal energy surplus kept on the payment side.

Suppose **one** terminal live vertex has at least $d$ current bare
neighbours, where $0\le d\le6$. The first rule maximises payment and
therefore pays at least $16+4d$. In the second branch, the failed first
trial forces $E_k\ge\beta+8$. Also $3e+2b\ge2d$ at the maximiser, so
$2e+4b\ge4d/3$. Together $16+2e+4b+2(E_k-\beta)\ge16+4d$.
It suffices that fewer than $q$ initial active vertices have $b-a<d$,
because every remaining live vertex retains all exterior neighbours.
This gives the $q$-th smallest $b-a$, capped at six. If the minimum
degree bound used in (4) gives more, the evaluator keeps the larger one.

## Optional experiments on paper

The following modifications are separate from the Lean schedule.

* **Parity.** Every $E_i$ is even by the handshake identity. On large loss
  steps the extra expense above eight is therefore at least
  $A_i=m_i+(m_i\bmod 2)$ when a witness is split. For whole loss the floor
  is $F=\beta-8+(\beta\bmod 2)$. Use discounts $2m_i-A_i$ and
  $(A_i-F)_+$ in (3). Their sum grows by at most two per unit increase
  of $m_i$, preserving monotone iteration. This option defaults to on.
* **Prescribed erasures.** If the JSON specifies the full initial
  histogram `D` of all $k+1$ deletions, including the terminal one,
  restrict eligible choices, top sums and row extrema to that pool.
  Keep the entire demand on the left of (1). The first choice must still
  maximise over all $S$. An empty eligible pool rejects the proposal.
  If `mdd` counts internal marked edges of $D$, orient each from earlier
  to later in the walk. Each decreases the later vertex's marked degree
  by at least one relative to its initial value. Consequently
  $\sum_{i<k} e_i(x_i)\le \sum_D e_0-\mathrm{mdd}$. This test can reject
  one allocation while leaving other allocations undecided.
* **Distinct choices.** For $0\le t\le k$ the score formula yields
  $3\sum_{i<k} e_i(x_i)\ge2ct+\sum_{i<t}r_i-2\operatorname{Top}_t(b)$,
  using bare degrees of the eligible pool. For integer multiplicities,
  minimise the sum of (2) with each individual candidate's $b$, assigning
  distinct vertices to times and requiring $H_0\ge r_i$. The actual walk
  is such an assignment. The script checks a matching and integer dual
  with equal values. A forbidden edge costs $Ck+1$, larger than any
  feasible total. The resulting lower bounds must respect both the
  internal marked-edge bound when available and $B/2$ at $h=c$.
* **Inactive load budget.** A deleted vertex removes
  $v=2(b-a)+z-w$ units of load at vertices outside $S$. These vertices
  all remain present. Summing their two comparison degrees gives their
  final load by `sides_active_load` applied to the inactive set. Thus
  $U=\sum_{\rm inactive}(z+2b)-\sum_{\rm untagged}\deg=\sum_D v$.
  This includes the marked contacts to inactive vertices. Even with
  $D$ unknown, the remaining $k+1-i$ deletions must cost at least the
  sum of that many smallest $v$ values in the pool. Subtract this sum
  from $U$ and take the positive part to get a nondecreasing upper
  bound $U_i^*$ for $\sum_{D_i}v$. In (1), for $t_y=8+a+d_r-e_0$,
  replace the top sum by the minimum over $\lambda=0,1/4,\ldots,10/4$ of
  $\lambda U_i^*+\operatorname{Top}_i(t_y-\lambda v_y)$ on the high pool.
  Every such price bounds $\sum_{D_i}t_y$, and the minimum remains
  nondecreasing in $i$. The price grid is a finite sensitivity test.

All extras involving a prescribed $D$ or the inactive budget refer to
the **actual** walk matching the terminal data. They need only hold
along that walk. The proof of iteration then uses suffix bounds along
this same walk, without a universal forecast for other traces.

## Reproduction

Run in this directory with Python 3.10 or newer, leaving assertions enabled.

```sh
python3 -B variable.py --host-only --no-parity
python3 -B variable.py --host-only --no-parity --payment --max-excess --exterior integer70.json integer62.json
python3 -B variable.py --distinct --max-excess --exterior --inactive-budget integer70.json integer62.json
python3 -B integer19.py
```

The first command reproduces these exact first-round rejections, all at
$\beta=16$. The first six come from `residual.json`, the last from
`integral.json`.

| $C$ | $n$ | $q$ | $s$ | $k$ | $\sigma$ | $\mathcal C(m)$ |
|---:|---:|---:|---:|---:|---:|---:|
| 18 | 133 | 19 | 57 | 19 | 32 | 60 |
| 19 | 147 | 19 | 57 | 19 | 32 | 216 |
| 19 | 147 | 19 | 83 | 29 | 32 | 78 |
| 19 | 147 | 21 | 63 | 21 | 32 | 152 |
| 19 | 148 | 19 | 57 | 19 | 32 | 62 |
| 19 | 149 | 19 | 71 | 30 | 16 | 111 |
| 19 | 147 | 19 | 83 | 29 | 32 | 114 |

Rejecting these examples says nothing about untested profiles at the
same orders. Fractional histograms are arithmetic relaxations. Integral
histograms also leave graph and walk realisability open.

At $(C,n,q,\beta)=(19,147,21,16)$ the second command uses (1)–(4).
The third adds the optional inactive budget, parity and distinct-choice
tests. The CLI reports `rejected_any` across all enabled tests.

| Input | $(s,k)$ | $\sigma$ | (3) | $\sum r_i$ | (4) | Available $P$ | (4) with extras |
|---|---:|---:|---:|---:|---:|---:|---:|
| `integer70.json` | 70, 23 | 70 | 20 | −159 | 898 | 942 | 948 |
| `integer62.json` | 62, 19 | 80 | 9 | −111 | 724 | 768 | 724 |

The inactive budget raises the first score sum to $-134$, enough to
reject that histogram on paper. The second survives those tests. [Integer19.md](Integer19.md) adds live capacity, joint discounts and reserved survivors.
The host-only score schedules and their payment comparisons use no
information about which vertices are chosen. A tighter treatment of
those choices could affect the remaining margin.
