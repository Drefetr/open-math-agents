# Coupling live order and marked excess

The proofs below apply to one deletion series on a $K_4$-free host. All
marked and bare relations are fixed in the original graph. Take integer
witness floors $Q\ge12$ and $\beta\ge16$. The repository proves $(20,16)$
without any ambient order condition in [intrinsic20](../Cap19Research/AdaptiveClosure/lean/Intrinsic20.lean).
There are $k$ preliminary deletions. Index $k$ means **before** the last
deletion. Write $U_i$ for the live set, $L_i=|U_i|$, $E_i$ for its marked
degree sum less $8L_i$, and $e_i$ for the selected marked degree in $U_i$
less eight. Then $E_k\ge\beta$, $L_k\ge Q$ and every live excess is nonnegative.

## Local charge and a stronger case of complete loss

At one preliminary step suppress $i$, put $V=U_{i+1}$, $R=U_i\setminus V$,
$t=|R|$, $D=E_i-E_{i+1}$ and $e=e_i$. The selected vertex $x$ is in $R$.
Write $p$ for the number of marked $R,V$ edges. Double counting gives

$$
 D=\sum_{y\in R}(\deg_{U_i}(y)-8)+p
   =2|E_{\rm mark}(R)|-8t+2p .
$$

Hence $D$ is even and $D\ge e+u$ with $u=(9+e-t)_+$, since
$x$ has at most $t-1$ neighbours in $R$.

* For $t\le11$, $D\ge8+2e$ by `energy_erase_small`. At $t=12$ one
  still has $D\ge2e$ by [energy_erase_twelve](../Cap19Research/AdaptiveClosure/lean/JointLoss.lean).
  Both follow by substituting the $K_4$-free Turán bound on the induced
  edges into $D=2\sum_{y\in R}(\deg_{U_i}(y)-8)+8t-2|E_{\rm mark}(R)|$.
* If any witness supported at stage $i$ meets both $R$ and $V$, it
  contains $x$. Otherwise the witness persists after erasing $x$, keeping
  all its vertices live. Consequently `energy_erase_with_extra` as used
  in [excess_step](../Cap19Research/AdaptiveClosure/lean/Prefix19.lean)
  gives $D\ge8+e$.
* If **no** witness at stage $i$ meets both parts, each $y\in R$ lies
  in a witness supported entirely in $R$. Indeed, its old witness is
  contained in $U_i$ by definition of liveness. Thus the live set on
  $R$ equals $R$, in particular $t\ge Q$. Its internal marked excess
  is at least $\beta$ by a witness through $x$. To see this directly,
  each vertex of this witness contributes at least its witness excess,
  and all remaining vertices have at least eight internal marked
  neighbours through their own witnesses. The second identity now yields

$$
             D\ge\beta+2p\ge\beta+2(9+e-t)_+ .
$$

The last estimate requires the dichotomy over **all** witnesses.
Knowing that one particular witness was lost would not justify the
internal minimum degree on the rest of $R$.

For $\lambda\ge0$, each case implies

$$
 D+\lambda t\ge8+\lambda+
 \min\{2e,\ e+11\lambda,\ \min(e,\beta-8)+(Q-1)\lambda\}.
$$

In fact the last entry can be replaced by
$\beta-8+(Q-1)\lambda+\min(2,\lambda)(9+e-Q)_+$.
This is the minimum of $\beta-8+2(9+e-t)_++(t-1)\lambda$ over
integer $t\ge Q$, by inspecting $Q$ and $\max(Q,9+e)$.
Denote the original minimum by $f_\lambda$. Adding from $i$ to $k-1$,
putting $r=k-i$ and using the two terminal floors gives

$$
 E_i\ge \beta+8r+\sum_{j=i}^{k-1}f_\lambda(e_j)
                     -\lambda(L_i-Q-r).
$$

Any proved $0\le m_j\le e_j$ can replace $e_j$ here by monotonicity.
For a fixed suffix the expression is concave piecewise linear and
eventually has slope $-(L_i-Q-r)\le0$. Zero and all nonnegative
pairwise intersections **within each row** of distinct slopes suffice.
For the strengthened version include the kink at 2 or expand the last
entry into its two affine lines. Rational slopes suffice by integrality.

## An integer recurrence for all suffixes

Write $a(m)=2\lceil m/2\rceil$. For each row use one pair $(w,v)$
guaranteeing $t-1\ge w$, $D-8\ge v$.

| Case | $w$ | $v$ at floor $m$ |
|---|---:|---:|
| At most 11 | 0 | $2m$ |
| Split, exactly 12 | 11 | $\max(a(m),2m-8)$ |
| Split, at least 13 | 12 | $a(m)$ |
| No split, at least 12 | $Q-1$ | $\max(a(\beta),a(m))-8$ |

These four pairs follow from the local proof, using $D\ge e$ also
in the last row. For the **refined** menu keep the first row and for each
$t=12,\ldots,\max(Q,13,9+m)$ take $w=t-1$, $u=(9+m-t)_+$ and

$$
 v=a\left(\max\{m+u,\ 2m\,{\bf1}_{t=12},\
                 \min(8+m,B_t)\}\right)-8,\qquad
 B_t=\begin{cases}+\infty & t<Q,\\ \beta+2u & t\ge Q.\end{cases}
$$

For larger actual losses the final listed pair suffices, since $u=0$
and the other terms have stabilised. Each refined pair guarantees at
least the charge of an applicable four-row choice of no greater weight.
At $m=13,Q=20,\beta=16$ and budget 19 this raises the single-step
minimum from 8 to 12 above the base eight.

Define $b_i=L_i-Q-(k-i)$, $g=b_0$, $Z_i=E_i-\beta-8(k-i)$,
$\sigma=Z_0$. Then $b_i-b_{i+1}=t_i-1$ and $Z_i-Z_{i+1}=D_i-8$.
Both terminal values are nonnegative. Define

$$
 F_k(b)=0,\qquad
 F_i(b)=\min_{(w,v)\ \text{at }m_i,\ w\le b}\{v+F_{i+1}(b-w)\}.
$$

This computes the exact minimum sum of row charges in the budget
relaxation. The first row choice leaves at most $b-w$ for the rest,
and any such choices concatenate. Thus $F_i(b_i)\le Z_i$ and
$F_i(g)\le Z_i$. The four-row cost is $O(k(g+1))$. This calculation
is exact only for the indicated relaxation.

For simultaneous upper tests $Z_i\le A_i(b_i)$, take the state $b$
as actual slack. Minimise over $0\le b'\le b-w$ in place of
$b-w$, and discard a state whenever its minimum exceeds $A_i(b)$,
including at $k$. This is still linear per row by prefix minima.
Keeping only the least surviving cost is valid because all tests are
upper bounds. Every actual path survives by backward induction.
For example at $(Q,\beta)=(20,16)$, $m=(12,10)$ and $g=23$,
the separate four-row minima 24 and 8 fit ceilings 24 and 10.
Together they fail. Charging at most 10 for the second row costs at
least 12 units of slack, leaving at most 11 and hence a charge at
least 16 for the first. A whole loss on the second row leaves only
four units, making the first charge 24. With ceiling 26 instead of 24
the assignment of weights $(11,12)$ works.

## Relation to existing bounds

* [VariableCost](../Cap19Research/AdaptiveClosure/lean/VariableCost.lean)
  with its best two prices subtracts the largest $\lfloor g/11\rfloor$
  values of $m$ and independently the largest $\lfloor g/(Q-1)\rfloor$
  values of $(m-\beta+8)_+$ from $2\sum m$. Every four-row assignment
  respects these counts and saves at most these discounts.
  [FlightCost](../Cap19Research/AdaptiveClosure/lean/FlightCost.lean)
  already permits even rounding.
* For [ReachEnergy](../Cap21Research/lean/ReachEnergy.lean), flag each
  nonsmall row as large. Its charge is at least $\min(m,8)$, while every
  small row pays at least $\min(m,8)+m$. The flags are shared by all
  suffixes and the root count is at most $\lfloor g/11\rfloor$.
  Minimising those charges on a single suffix subtracts the largest
  such $m$ values from $\sum(\min(m,8)+m)$. Dropping even the flag
  term recovers the [CappedSuffix](../Cap21Research/lean/CappedSuffix.lean)
  floor. Separate suffix minima do not reproduce simultaneous flags,
  remnant labels or auxiliary root tests.
* Each allowed pair has $v+\lambda w\ge f_\lambda(m)$, so the
  four-row minimum dominates the optimised potential on each suffix.
  The scalar and independent integer discounts are incomparable.
  At $Q=20,\beta=16$, $(m,g)=((11,11),22)$ gives scalar 22,
  VariableCost 19, Reach alone 16 and four-row 28. For $((8),10)$
  the scalar is $96/11$ against 16 for all three integer tests.
* [JointPayment](../Cap19Research/AdaptiveClosure/lean/JointPayment.lean)
  already shares the three exceptional counts and prices a supplement
  on each **initial** live row. The four-row recurrence prices a
  **lower** schedule of selected excesses for energy. For payment one
  needs **upper** bounds on possible savings. At fixed counts sort
  excesses decreasingly, assigning whole, larger split, twelve, then
  small. To prove optimality, differences of adjacent costs in the
  opposite order are $\min(8,2m-a(m))$, $(2m-8-a(m))_+$,
  and $\min(8,8+a(m)-a(\beta))$. All are nondecreasing.
  Swapping any inverted pair therefore never increases total cost.
  Enumerate whole and larger split counts, filling remaining slots
  with as many twelves as possible. This proves the independent
  count algorithm `ordered`. It applies to the four-row menu without
  time-dependent ceilings.

## Feeding back score and touch information

Let $c=C-8$. An initial active row has excess $e^0$, total bare degree
$B$ and bare degree $A$ into the active set. Write $H=3e+2B_i-2c$
for the current score, maximised at each preliminary step.
Suppose earlier choices had scores at least $r$ and the maximum at
step $i$ is below $r$. Let $X=\{H^0\ge r\}$,
$d=\min(e^0,\lfloor(H^0-r+3)/3\rfloor)$ on $X$, and
$u_y=\min(e_y^0,\lfloor(r-1+2(c-B_y+A_y))/3\rfloor)$ on all rows.

Let $P_i$ be the analogous minimum for the first $i$ rows.
For **one and the same** $0\le b\le g$, put $\ell=Q+k-i+b$.
At least $\ell$ values of $u$ must be nonnegative, and

$$
 F_i(b)\le\min\left\{
 \sigma-P_i(g-b),\
 \sigma-\sum_Xd+\operatorname{Top}_i\{8+A+d-e^0:y\in X\},\
 \operatorname{Top}_{\ell}(u)-\beta-8(k-i)\right\}.
$$

Here Top sums largest positive entries with zero padding. Take $b=b_i$
for the proof. The first bound splits the actual budget at $i$.
For the second use the weighted touch inequality in
[Variable.md](../Cap19Research/AdaptiveClosure/Variable.md).
Surviving high rows need at least $d$ lost contacts, and lost rows
pay $d$ from their excess. Subtract $e^0-d$ at each earlier choice
and bound its bare contacts by $A$, giving precisely the displayed
bound. Finally each of the $\ell$ live vertices retains at least
$B-A$ bare neighbours, so its excess lies in $[0,u_y]$.

If no $b$ works, force score at least $r$ and hence selected excess at
least $\max(0,\lceil(r+2(c-\max_X B))/3\rceil)$. Start at the true
root maximum and $-2c$ elsewhere. Scan thresholds at each later index
only up to the previous proved score bound. Recompute costs on the new
floors and iterate. All bounds persist by induction, increasing the
threshold shrinks $X$, and finitely many bounded integers can increase
only finitely often. The calculation requires no conjectured fixed point.

For payment let $M$ be the largest $k$ initial live excesses, and
$J=2\sum M-F_0(g;M)$ using the **four-row** menu. Every row saving
$2e-v(e)$ is nondecreasing. Distinct choices have actual excesses
bounded, in decreasing order, by $M$, so $2\sum e_i\le\sigma+J$.
With score floors $r_i$ and $h=\min(B-A)$ on the initial active rows,
[Series.bill](../Cap19Research/AdaptiveClosure/lean/Selection.lean) gives

$$
 p\ge (4C-16)k+2\sum r_i-2(\sigma+J)+16+4h.
$$

Indeed a preliminary row pays $4C-16+2H_i-4e_i$ and the terminal
choice retains all its initially exterior bare neighbours.
[Ledger.width](../Cap19Research/AdaptiveClosure/lean/LoadLedger.lean)
and nonnegative credit upper bound $p$ by host width less the sum
of both terminal degree totals.

## Controls

Run `python3 -B RamseyRelative/energy.py` at repository root with
assertions enabled. The script uses the standard library and integer
or rational arithmetic. It tests 3,024 short cases by full enumeration,
checks the examples above, and reads the existing arithmetic profiles.
It also reproduces the two historical $Q=21$ touch controls from
Variable.md. The main rows below use $Q=20,\beta=16$ throughout.
Costs exclude the base eight per preliminary step and terminal floor.
The two DP menus agree on these profiles.

| Initial rows | $s,k$ | $\sigma$ | Coupled $\sum r_i$ | Variable | Reach | Scalar | DP | Payment floor |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `integer70.json`, cap 19 | 70,23 | 70 | −67 | 20 | 20 | 226/11 | 22 | 1086 |
| `integer62.json`, cap 19 | 62,19 | 80 | −94 | 9 | 9 | 106/11 | 10 | 772 |
| `Profiles20.profile160` | 70,26 | 42 | −172 | 22 | 22 | 266/11 | 26 | 1212 |
| `EdgeUnit178Hosts`, cap 21 | 94,35 | 40 | −310 | 21 | 21 | 225/11 | 22 | 1636 |

Each cost column uses the **same** forced schedule within each row.
The change in $\sum r_i$ versus touch alone includes the effect of
live capacity. At cap 19 the two payment ceilings are 942 and 768.
Both profiles were already excluded by earlier combinations of tests
in [Integer19.md](../Cap19Research/AdaptiveClosure/Integer19.md).
At caps 20 and 21 the profiles also specify selected excess labels.
Using those as exact values instead gives costs

| Labelled rows | Variable | Reach | Scalar | DP | $\sigma$ |
|---|---:|---:|---:|---:|---:|
| [profile160](../Cap20Research/lean/Profiles20.lean) | 45 | 45 | 189/4 | 50 | 42 |
| [EdgeUnit178Hosts](../Cap21Research/lean/EdgeUnit178.lean) | 71 | 71 | 763/11 | 72 | 40 |

Thus even the projected older bounds reject those exact assignments.
The old obstruction theorems apply to particular weaker checker
interfaces. None of these tests rules out alternative labels or new
weights. These controls do not certify an endpoint or supply a
Ramsey-relative extension.

## Lean boundary

All new inequalities here have paper proofs. The script adds no trust
dependency. In a standalone extension of `JointLoss` and `ReachEnergy`
the next declarations would be `noSplit_live : liveSet G R = R` under
the no-split hypothesis, `noSplit_drop : β + 2 * cutMass M V R ≤ D`
with the witness floor, `potential_step` after clearing a rational
denominator, then `Series.budget : F k g m ≤ energy G P - seriesBase β k`
for a proved schedule on that suffix and an upper budget $g$.
Use `energy_contains` on $R$, `energy_drop`, handshake parity,
`Series.threshold` and induction as in `Reach.suffix`.
