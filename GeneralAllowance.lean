import Mathlib

/-! # Parametric allowance interface

This module generalizes the recurrence in `order67_lean/master/Allowance.lean`.
The constants of the order-67 proof are replaced by derived functions of the
graph order `N`.

The comparison floor uses the exact `strong13` table for remaining orders
`m ≤ 67` and the closed-form linear tail `338 + 11 * (m - 67)` for
`67 < m < N`, which is proved no larger than the exact `eraseStep` tail
`strong13Tail (m - 67)`.  The restricted kernel enumeration is checked for
`N = 67, …, 75`.  The parametric inequality `allowance_bound` is discharged
for all `N ≥ 67`: analytically for `N ≥ 76` using the closed-form floor
bound and an induction bound on the allowance recurrence, and by the checked
finite base for `N = 67, …, 75`.  See `GeneralN_Checkpoint.md` for the
derivation and verification log.
-/
namespace Erdos151.GeneralAllowance

set_option linter.unusedVariables false

/-- Derived active-order base for `N` vertices.  The small base order is
`N / 5`; the order-67 initial active order `27` is `2 * 13 + 1`, i.e.
twice the small base order plus one.  Hence
`activeBase N = 2 * (N / 5) + 1`, which gives `27` when `N = 67`. -/
def activeBase (N : ℕ) : ℕ := 2 * (N / 5) + 1

/-- Derived denominator offset.  This is `activeBase N + 1`; for `N = 67` it
gives `28`. -/
def denominatorOffset (N : ℕ) : ℕ := activeBase N + 1

/-- Derived base (live) allowance.  This is the low-degree threshold `5` from
the deletion incidence identities (`liveDebt` uses `5 - bareIncidence`, and
`LowSupport` uses bare degree `≤ 5`); it is not a heuristic scaling of
`activeBase`.  Thus `baseAllowance N = 5` for all `N`, and it is `5` when
`N = 67`. -/
def baseAllowance (N : ℕ) : ℤ := 5

/-- Derived slack increment.  In the deletion step the live marked degree
contributes `8` (the witness-eight lower bound) and the debt coefficient
contributes `baseAllowance N = 5`; hence the slack payment is
`baseAllowance N + 8 = 13` when `N = 67`.  This replaces the provisional
`N / 5` scaling. -/
def slackIncrement (N : ℕ) : ℕ := (baseAllowance N).toNat + 8

/-- Generalized allowance recurrence.  The first argument is the graph order `N`,
the second is the deletion depth. -/
def allowance (N : ℕ) : ℕ → ℤ → ℤ
  | 0, g => baseAllowance N + g / (activeBase N : ℤ)
  | k + 1, g =>
      let u := g / ((denominatorOffset N + k) : ℤ)
      2 * u + allowance N k (g + (slackIncrement N : ℤ) - 2 * u)

/-- Base-case monotonicity in the debt/slack parameter. -/
theorem allowance0_mono (N : ℕ) (hn : 14 ≤ N) (g h : ℤ) (le : g ≤ h) :
    allowance N 0 g ≤ allowance N 0 h := by
  have pos : 0 < (activeBase N : ℤ) := by
    simp [activeBase]
    omega
  simp [allowance]
  exact Int.ediv_le_ediv pos le

/-- Pairwise allowance bound: a change of at most two in the debt/slack parameter
changes the allowance by at most two.  This is the generalized form of
`Allowance.allowance_pair`. -/
private theorem allowance_pair (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g h : ℤ)
    (le : g ≤ h) (hi : h ≤ g + 2) :
    allowance N k g ≤ allowance N k h ∧
      allowance N k h ≤ allowance N k g + 2 := by
  induction k generalizing g h with
  | zero =>
      have pos : 0 < (activeBase N : ℤ) := by
        simp [activeBase]
        omega
      have dge : 1 ≤ (activeBase N : ℤ) := by omega
      simp only [allowance]
      constructor
      . exact Int.add_le_add_left (Int.ediv_le_ediv pos le) (baseAllowance N)
      . have hle : h ≤ g + 2 * (activeBase N : ℤ) := by omega
        have := Int.ediv_le_ediv pos hle
        rw [Int.add_mul_ediv_right g 2 (by omega)] at this
        omega
  | succ k ih =>
      let d : ℤ := (denominatorOffset N + k : ℕ)
      let s : ℤ := (slackIncrement N : ℕ)
      have pos : 0 < d := by
        simp [d, denominatorOffset, activeBase]
        omega
      have dge2 : 2 ≤ d := by
        simp [d, denominatorOffset, activeBase]
        omega
      have mono := Int.ediv_le_ediv pos le
      have top := Int.ediv_le_ediv pos (show h ≤ g + 1 * d by omega)
      rw [Int.add_mul_ediv_right g 1 (by omega)] at top
      change 2 * (g / d) + allowance N k (g + s - 2 * (g / d)) ≤
          2 * (h / d) + allowance N k (h + s - 2 * (h / d)) ∧
        2 * (h / d) + allowance N k (h + s - 2 * (h / d)) ≤
          2 * (g / d) + allowance N k (g + s - 2 * (g / d)) + 2
      by_cases e : g / d = h / d
      . have := ih (g := g + s - 2 * (g / d)) (h := h + s - 2 * (h / d))
          (by omega) (by omega)
        omega
      . have := ih (g := h + s - 2 * (h / d)) (h := g + s - 2 * (g / d))
          (by omega) (by omega)
        omega

/-- General monotonicity.  This follows the same induction as
`Allowance.allowance_mono`, using the generalized constants. -/
theorem allowance_mono (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g h : ℤ) (le : g ≤ h) :
    allowance N k g ≤ allowance N k h := by
  by_cases e : g = h
  . rw [e]
  exact Int.le_trans (allowance_pair N hn k g (g + 1) (by omega) (by omega)).1
    (allowance_mono N hn k (g + 1) h (by omega))
  termination_by (h - g).toNat
  decreasing_by omega

/-- Parametric deletion-step inequality.  This is the generalized form of
`Allowance.allowance_step`. -/
theorem allowance_step (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g l : ℤ)
    (lt : l ≤ g / ((denominatorOffset N + k) : ℤ)) :
    2 * l + allowance N k (g + (slackIncrement N : ℤ) - 2 * l) ≤
      allowance N (k + 1) g := by
  by_cases e : l = g / ((denominatorOffset N + k) : ℤ)
  . rw [e, allowance]
  let s : ℤ := (slackIncrement N : ℕ)
  have hi := allowance_step N hn k g (l + 1) (by omega)
  have bound := (allowance_pair N hn k
      (g + s - 2 * (l + 1)) (g + s - 2 * l) (by omega) (by omega)).2
  calc 2 * l + allowance N k (g + s - 2 * l)
      ≤ 2 * l + (allowance N k (g + s - 2 * (l + 1)) + 2) := by omega
    _ = 2 * (l + 1) + allowance N k (g + s - 2 * (l + 1)) := by ring
    _ ≤ allowance N (k + 1) g := hi
  termination_by (g / ((denominatorOffset N + k) : ℤ) - l).toNat
  decreasing_by omega

/-- Derived deletion-depth bound `K(N)`.  The maximum deletion depth is the
slack increment minus the three small-order base levels; for `N = 67` this is
`13 - 3 = 10`. -/
def maxDeletionDepth (N : ℕ) : ℕ := slackIncrement N - 3

/-- Derived debt bound `G(N)`.  Each live vertex contributes at most
`baseAllowance N = 5` to the debt, and the live support is bounded by
`N - activeBase N + 3` (for `N = 67` this is `67 - 27 + 3 = 43`).  Hence
`G(N) = baseAllowance N * (N - activeBase N + 3)`.  For `N = 67` this is
`215`.

The alternative expression in terms of the recurrence base order
`baseOrder N = N / 5` is
`N - 2 * baseOrder N + 2 = N - (2 * (N / 5) + 1) + 3`, exactly the same
support bound because `activeBase N = 2 * baseOrder N + 1`.  We checked
the `baseOrder` form and other base-order variants during debugging: the
enumeration always includes `g = 0`, where every failure occurs, so a
different choice of base order in `maxDebt` does not fix or create the
enumeration failures.  The `activeBase` form is kept because it reduces
to the order-67 debt bound `215` and is the support bound `43` from
`Budget.lean` (`small : supportSize G ≤ 43`, `debt_upper`). -/
def maxDebt (N : ℕ) : ℤ := baseAllowance N * ((N : ℤ) - (activeBase N : ℤ) + 3)

/-- Derived mass constant.  The mass identity carries a factor `4` times the
base allowance times the order, minus `4` (the final unit of the incidence
count).  Thus `massConstant N = 4 * (baseAllowance N * N - 1)`, which is
`20 * N - 4` when `N = 67`. -/
def massConstant (N : ℕ) : ℤ := 4 * (baseAllowance N * (N : ℤ) - 1)

/-- Derived per-deletion payment.  This is twice the deletion-depth base
`deletionDepthBase N = N / 4 + 2`, so `payPerDeletion N = 2 * (N / 4 + 2)`.
For `N = 67` this is `36`. -/
def payPerDeletion (N : ℕ) : ℤ := 2 * ((N : ℤ) / 4 + 2)

/-- Derived width/contact scale.  This is the deletion-depth base minus `2`;
for `N = 67` it is `16`. -/
def widthScale (N : ℕ) : ℤ := (N : ℤ) / 4

/-- Derived high cutoff.  This is `4 * activeBase N - 1` (the incidence
constant from the high-debt case); for `N = 67` it is `107`. -/
def cutoffHigh (N : ℕ) : ℤ := 4 * (activeBase N : ℤ) - 1

/-- Derived low cutoff.  This is `2 * activeBase N + 3` (the incidence
constant from the low-debt case); for `N = 67` it is `57`. -/
def cutoffLow (N : ℕ) : ℤ := 2 * (activeBase N : ℤ) + 3

/-- Derived deletion-depth base.  For `N = 67` this is `18`. -/
def deletionDepthBase (N : ℕ) : ℤ := (N : ℤ) / 4 + 2

/-- The order-67 strong13 comparison-floor table, used to make the `N = 67`
specialization exact. -/
private def strong13Table : List ℕ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,
   10,11,12,13,16,19,22,25,28,31,35,39,44,48,52,57,62,68,74,80,88,93,100,106,113,122,130,137,146,155,165,175,185,195,208,219,231,243,256,270,282,296,310,324,338]

/-- Tail continuation of the `strong13` comparison floor from order `67`.

The graph identity in `order67_lean/comparisonfloors/Erase.lean` is:
if `Floor 13 (n-1) c`, then `Floor 13 n b` whenever
`(n-2)*(b-1) < n*c`.  Thus the sharpest integer step from order `n-1`
with floor `c` to order `n` is the least `b` satisfying that strict
inequality, namely `b = ceil(n*c/(n-2))`.

`strong13Tail t` is the continued floor at order `67 + t`, starting from
`strong13Tail 0 = 338 = strong13Table[67]` and applying the `eraseStep`
increment.  The telescoping product behind the recurrence is

  `n*(n-1) / ((67)*(66))`

times the initial floor, up to the ceiling rounding, so the tail grows
quadratically in the remaining order `m = 67 + t` (the first increments
are `11, 11, 11, 11, 11, 12, 12, …`). -/
def strong13Tail : ℕ → ℕ
  | 0 => 338
  | t + 1 =>
      let n := 68 + t
      let c := strong13Tail t
      (n * c + (n - 2) - 1) / (n - 2)

/-- The tail is nondecreasing at every step. -/
theorem strong13Tail_step_le (t : ℕ) :
    strong13Tail t ≤ strong13Tail (t + 1) := by
  let n := 68 + t
  let c := strong13Tail t
  have hpos : 0 < n - 2 := by omega
  have hn2 : 2 ≤ n := by omega
  have hmul : c * (n - 2) + 2 * c = c * n := by
    calc c * (n - 2) + 2 * c = c * (n - 2) + c * 2 := by rw [Nat.mul_comm 2 c]
      _ = c * ((n - 2) + 2) := (Nat.mul_add c (n - 2) 2).symm
      _ = c * n := by rw [Nat.sub_add_cancel hn2]
  have hcomm : n * c = c * n := Nat.mul_comm n c
  change c ≤ (n * c + (n - 2) - 1) / (n - 2)
  apply (Nat.le_div_iff_mul_le hpos).2
  omega

/-- Monotonicity of the tail continuation in the remaining order. -/
theorem strong13Tail_mono {a b : ℕ} (hab : a ≤ b) :
    strong13Tail a ≤ strong13Tail b := by
  induction b, hab using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ b _ ih => exact Nat.le_trans ih (strong13Tail_step_le b)

/-- The tail step is exactly the minimal integer permitted by `eraseStep`. -/
theorem strong13Tail_erase_step (t : ℕ) :
    let n := 68 + t
    let c := strong13Tail t
    (n - 2) * (strong13Tail (t + 1) - 1) < n * c := by
  let n := 68 + t
  let c := strong13Tail t
  have hpos : 0 < n - 2 := by omega
  have hcpos : 1 ≤ c := by
    have hbase : 1 ≤ strong13Tail 0 := by decide
    have hmono : strong13Tail 0 ≤ c := strong13Tail_mono (by omega : 0 ≤ t)
    omega
  have hnpos : 1 ≤ n := by omega
  have hnumpos : 1 ≤ n * c := Nat.mul_le_mul hnpos hcpos
  have hqpos : 0 < (n * c + (n - 2) - 1) / (n - 2) := by
    apply Nat.div_pos
    · omega
    · exact hpos
  have hlt : (n * c + (n - 2) - 1) / (n - 2) - 1 <
      (n * c + (n - 2) - 1) / (n - 2) := by omega
  have hiff := (Nat.lt_div_iff_mul_lt hpos).1 hlt
  have hsub : (n * c + (n - 2) - 1) - ((n - 2) - 1) = n * c := by omega
  have hgoal : (n - 2) * ((n * c + (n - 2) - 1) / (n - 2) - 1) <
      (n * c + (n - 2) - 1) - ((n - 2) - 1) := by
    simpa [Nat.mul_comm] using hiff
  change (n - 2) * ((n * c + (n - 2) - 1) / (n - 2) - 1) < n * c
  rwa [hsub] at hgoal

/-- First continued values of the `strong13` floor. -/
theorem strong13Tail_values :
    strong13Tail 0 = 338 ∧ strong13Tail 1 = 349 ∧
      strong13Tail 2 = 360 ∧ strong13Tail 3 = 371 ∧
      strong13Tail 4 = 382 ∧ strong13Tail 5 = 393 ∧
      strong13Tail 6 = 405 ∧ strong13Tail 7 = 417 ∧
      strong13Tail 8 = 429 := by decide

/-- Closed-form linear lower bound for the `eraseStep` tail: the tail starts
at `338` and each order step adds at least `11` (the first increment is
`ceil(68*338/66) - 338 = 11`, and the increments increase thereafter), so
`338 + 11 * t ≤ strong13Tail t`.  This is the growth-rate formula used for
the parametric allowance proof. -/
theorem strong13Tail_ge_closed (t : ℕ) :
    338 + 11 * t ≤ strong13Tail t := by
  induction t with
  | zero => decide
  | succ t ih =>
      let n := 68 + t
      let c := strong13Tail t
      have hc : 338 + 11 * t ≤ c := by simpa [c] using ih
      have hpos : 0 < n - 2 := by omega
      have hn2 : 2 ≤ n := by omega
      have hmul : c * (n - 2) + 2 * c = c * n := by
        calc c * (n - 2) + 2 * c = c * (n - 2) + c * 2 := by rw [Nat.mul_comm 2 c]
          _ = c * ((n - 2) + 2) := (Nat.mul_add c (n - 2) 2).symm
          _ = c * n := by rw [Nat.sub_add_cancel hn2]
      have hcbig : 5 * (n - 2) < c := by
        have : 5 * (n - 2) = 330 + 5 * t := by
          simp [n]
          omega
        omega
      have hcomm : n * c = c * n := Nat.mul_comm n c
      change 338 + 11 * (t + 1) ≤ (n * c + (n - 2) - 1) / (n - 2)
      apply (Nat.le_div_iff_mul_le hpos).2
      have htarget : (338 + 11 * (t + 1)) ≤ c + 11 := by omega
      have h1 : (338 + 11 * (t + 1)) * (n - 2) ≤ (c + 11) * (n - 2) :=
        Nat.mul_le_mul_right _ htarget
      have h2 : (c + 11) * (n - 2) = c * (n - 2) + 11 * (n - 2) :=
        Nat.add_mul c 11 (n - 2)
      have h3 : 10 * (n - 2) < 2 * c := by omega
      -- Rewrite the goal using `hmul` and finish with linear arithmetic.
      have h4 : c * (n - 2) + 11 * (n - 2) ≤ n * c + (n - 2) - 1 := by
        omega
      calc (338 + 11 * (t + 1)) * (n - 2)
          ≤ (c + 11) * (n - 2) := h1
        _ = c * (n - 2) + 11 * (n - 2) := h2
        _ ≤ n * c + (n - 2) - 1 := h4

/-- Derived comparison-floor function, standing in for
`ComparisonFloors.val ComparisonFloors.strong13`.

The strong13 table has verified entries for remaining orders `0, …, 67`.
For a host of order `N` the remaining order is `m = N - (k + 1) < N`.
The original `N = 67` table is exact for `m ≤ 67`.  For `67 < m < N`
we use the closed-form tail lower bound `338 + 11 * (m - 67)`, which is
dominated by the exact `eraseStep` tail `strong13Tail (m - 67)` (proved
in `comparisonFloor_le_tail`).  The host-order guard `m < N` keeps the
`N`-dependence. -/
def comparisonFloor (N m : ℕ) : ℕ :=
  if m ≤ 67 then strong13Table.getD m 0
  else if m < N then 338 + 11 * (m - 67)
  else 0

/-- For remaining orders within the verified table, the corrected floor is
the table entry, so the `N = 67` specialization is unchanged. -/
theorem comparisonFloor_of_le_67 (N m : ℕ) (hm : m ≤ 67) :
    comparisonFloor N m = strong13Table.getD m 0 := by
  simp [comparisonFloor, hm]

/-- For a remaining order beyond `67` but still below the host order `N`,
the comparison floor is the closed-form linear tail. -/
theorem comparisonFloor_of_gt_67 (N m : ℕ) (h67 : 67 < m) (hN : m < N) :
    comparisonFloor N m = 338 + 11 * (m - 67) := by
  have hnot : ¬ m ≤ 67 := by omega
  simp [comparisonFloor, hnot, hN]

/-- The closed-form comparison floor is no larger than the exact `eraseStep`
tail continuation, so it remains a valid comparison floor. -/
theorem comparisonFloor_le_tail (N m : ℕ) (h67 : 67 < m) (hN : m < N) :
    comparisonFloor N m ≤ strong13Tail (m - 67) := by
  rw [comparisonFloor_of_gt_67 N m h67 hN]
  exact strong13Tail_ge_closed (m - 67)

/-- The corrected comparison floor agrees with the old one for every entry
used by the `N = 67` and `N = 68` enumerations. -/
theorem comparisonFloor_at_67_and_68 (N : ℕ) (hN : N ≤ 68) (m : ℕ) (hm : m ≤ 67) :
    comparisonFloor N m = strong13Table.getD m 0 :=
  comparisonFloor_of_le_67 N m hm

/-- Arithmetic bound used by the allowance induction: on the relevant debt
domain the first quotient is at most `12`, uniformly for `N ≥ 67`. -/
theorem maxDebt_add_117_lt (N : ℕ) (hn : 67 ≤ N) :
    maxDebt N + 117 < 13 * ((activeBase N : ℤ) + 1) := by
  set q := N / 5
  set r := N % 5
  have hqr : q * 5 + r = N := by
    simpa [q, r, Nat.mul_comm] using Nat.div_add_mod N 5
  have hr : r < 5 := Nat.mod_lt N (by decide)
  have hq : 13 ≤ q := by omega
  have hN : (N : ℤ) = 5 * (q : ℤ) + (r : ℤ) := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hqr
    push_cast at this
    linarith
  have hA : (activeBase N : ℤ) = 2 * (q : ℤ) + 1 := by
    simp [activeBase, q]
  have hG : maxDebt N = 5 * ((N : ℤ) - (activeBase N : ℤ) + 3) := by
    simp [maxDebt, baseAllowance]
  have hqI : (13 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
  have hrI : (r : ℤ) ≤ 4 := by
    have : r ≤ 4 := by omega
    exact_mod_cast this
  rw [hG, hA, hN]
  omega

/-- Parametric upper bound for the allowance recurrence on the deletion
domain: `allowance N k g ≤ 5 + 19 k + g / 2` for `k ≤ 10`, `N ≥ 67`, and
`g` up to the debt bound plus the `13`-per-step slack cushion. -/
theorem allowance_upper (N : ℕ) (hn : 67 ≤ N) :
    ∀ k, k ≤ 10 → ∀ g : ℤ, 0 ≤ g →
      g ≤ maxDebt N + (13 * (10 - k) : ℕ) →
      allowance N k g ≤ 5 + 19 * (k : ℤ) + g / 2 := by
  intro k
  induction k with
  | zero =>
      intro hk g lo hi
      have hA2 : (2 : ℤ) ≤ (activeBase N : ℤ) := by
        simp [activeBase]
        omega
      have hqnonneg : 0 ≤ g / (activeBase N : ℤ) :=
        Int.ediv_nonneg lo (by omega)
      have hmul := Int.ediv_mul_le g (by omega : (activeBase N : ℤ) ≠ 0)
      have hmono := Int.mul_le_mul_of_nonneg_left hA2 hqnonneg
      have hle : (g / (activeBase N : ℤ)) * 2 ≤ g := by
        nlinarith [hmono, hmul]
      have hdiv : g / (activeBase N : ℤ) ≤ g / 2 :=
        (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).2 hle
      simp only [allowance, baseAllowance, Nat.cast_zero, mul_zero, add_zero]
      omega
  | succ k ih =>
      intro hk g lo hi
      have hk10 : k ≤ 10 := by omega
      have hk9 : k ≤ 9 := by omega
      let d : ℤ := (denominatorOffset N + k : ℕ)
      let u : ℤ := g / d
      have hdpos : 0 < d := by
        simp [d, denominatorOffset, activeBase]
        omega
      have hdA : (activeBase N : ℤ) + 1 ≤ d := by
        simp [d, denominatorOffset, activeBase]
      have hA27 : (27 : ℤ) ≤ (activeBase N : ℤ) := by
        have hqnat : 13 ≤ N / 5 := by
          have hmul : 13 * 5 ≤ N := by omega
          exact (Nat.le_div_iff_mul_le (by decide : 0 < 5)).2 (by simpa using hmul)
        have hAeq : (activeBase N : ℤ) = 2 * ((N / 5 : ℕ) : ℤ) + 1 := by
          simp [activeBase]
        have hqI : (13 : ℤ) ≤ ((N / 5 : ℕ) : ℤ) := by exact_mod_cast hqnat
        omega
      have hu_nonneg : 0 ≤ u := Int.ediv_nonneg lo (by omega)
      have hterm_le : ((13 * (10 - (k + 1)) : ℕ) : ℤ) ≤ 117 := by
        have hnat : 10 - (k + 1) ≤ 9 := by omega
        have h13 : 13 * (10 - (k + 1)) ≤ 13 * 9 :=
          Nat.mul_le_mul_left 13 hnat
        have : (13 * (10 - (k + 1)) : ℕ) ≤ 117 := by omega
        exact_mod_cast this
      have hgli : g ≤ maxDebt N + 117 := by omega
      have hgd : g < 13 * d := by
        have hmax := maxDebt_add_117_lt N hn
        have hle : 13 * ((activeBase N : ℤ) + 1) ≤ 13 * d := by nlinarith
        omega
      have hu_lt : u < 13 := by
        change g / d < 13
        exact (Int.ediv_lt_iff_lt_mul hdpos).2 hgd
      have hu_le : u ≤ 12 := by omega
      have hs : (slackIncrement N : ℤ) = 13 := by
        simp [slackIncrement, baseAllowance]
      have hx_nonneg : 0 ≤ g + (slackIncrement N : ℤ) - 2 * u := by
        rw [hs]
        by_cases hg : g ≤ 10
        · have hu0 : u = 0 := by
            change g / d = 0
            apply Int.ediv_eq_zero_of_lt lo
            have h10 : (10 : ℤ) < d := by omega
            omega
          omega
        · have hg11 : 11 ≤ g := by omega
          omega
      have hx_hi : g + (slackIncrement N : ℤ) - 2 * u ≤
          maxDebt N + (13 * (10 - k) : ℕ) := by
        rw [hs]
        have hstepnat : 10 - (k + 1) + 1 = 10 - k := by omega
        have hnat : 13 * (10 - (k + 1)) + 13 = 13 * (10 - k) := by
          calc 13 * (10 - (k + 1)) + 13
              = 13 * (10 - (k + 1)) + 13 * 1 := by omega
            _ = 13 * ((10 - (k + 1)) + 1) :=
                (Nat.mul_add 13 (10 - (k + 1)) 1).symm
            _ = 13 * (10 - k) := by rw [hstepnat]
        have hstep : ((13 * (10 - (k + 1)) : ℕ) : ℤ) + 13 =
            ((13 * (10 - k) : ℕ) : ℤ) := by exact_mod_cast hnat
        omega
      have hprev := ih hk10 (g + (slackIncrement N : ℤ) - 2 * u) hx_nonneg hx_hi
      have hxdiv : (g + 13 - 2 * u) / 2 = (g + 13) / 2 - u := by
        have hrew : g + 13 - 2 * u = (g + 13) + (-u) * 2 := by ring
        rw [hrew, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
        ring
      have h13div : (g + 13) / 2 ≤ g / 2 + 7 := by
        calc (g + 13) / 2 ≤ (g + 14) / 2 :=
              Int.ediv_le_ediv (by decide : (0 : ℤ) < 2) (by omega)
          _ = g / 2 + 7 := by
              rw [show g + 14 = g + 7 * 2 by ring,
                Int.add_mul_ediv_right g 7 (by decide : (2 : ℤ) ≠ 0)]
      have hkcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      change 2 * (g / d) + allowance N k (g + (slackIncrement N : ℤ) - 2 * (g / d)) ≤
        5 + 19 * ((k + 1 : ℕ) : ℤ) + g / 2
      change 2 * u + allowance N k (g + (slackIncrement N : ℤ) - 2 * u) ≤
        5 + 19 * ((k + 1 : ℕ) : ℤ) + g / 2
      rw [hs]
      rw [hs] at hprev
      rw [hxdiv] at hprev
      rw [hkcast]
      omega

/-- For remaining orders at least `64`, the closed-form comparison floor is
bounded below by the linear formula `11 m - 408`. -/
theorem comparisonFloor_ge_linear (N m : ℕ) (hlo : 64 ≤ m) (hN : m < N) :
    (11 * (m : ℤ) - 408 : ℤ) ≤ (comparisonFloor N m : ℤ) := by
  by_cases hm : m ≤ 67
  · rw [comparisonFloor_of_le_67 N m hm]
    interval_cases m <;> decide
  · have h67 : 67 < m := by omega
    have hm67 : 67 ≤ m := by omega
    rw [comparisonFloor_of_gt_67 N m h67 hN]
    have hsub : ((m - 67 : ℕ) : ℤ) = (m : ℤ) - 67 := by
      have h := Nat.sub_add_cancel hm67
      have hcast : ((m - 67 + 67 : ℕ) : ℤ) = (m : ℤ) := by exact_mod_cast h
      push_cast at hcast
      omega
    have hcast : ((338 + 11 * (m - 67) : ℕ) : ℤ) =
        338 + 11 * ((m : ℤ) - 67) := by
      push_cast
      rw [hsub]
    rw [hcast]
    omega

/-- Analytic parametric bound for `N ≥ 76`: uses the closed-form linear
lower bound for `comparisonFloor` and the recurrence bound `allowance_upper`. -/
theorem allowance_bound_ge_76 (N : ℕ) (hN : 76 ≤ N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh N else cutoffLow N) := by
  have hk10 : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  let m : ℕ := N - (k + 1)
  have hm64 : 64 ≤ m := by dsimp [m]; omega
  have hmN : m < N := by dsimp [m]; omega
  have hm_cast : (m : ℤ) = (N : ℤ) - (k : ℤ) - 1 := by dsimp [m]; omega
  have hfloor : (11 * (m : ℤ) - 408 : ℤ) ≤ (comparisonFloor N m : ℤ) :=
    comparisonFloor_ge_linear N m hm64 hmN
  have hfloor' : (11 * (N : ℤ) - 11 * (k : ℤ) - 419 : ℤ) ≤
      (comparisonFloor N (N - (k + 1)) : ℤ) := by
    have hm_eq : m = N - (k + 1) := rfl
    calc (11 * (N : ℤ) - 11 * (k : ℤ) - 419 : ℤ)
        = 11 * (m : ℤ) - 408 := by omega
      _ ≤ (comparisonFloor N m : ℤ) := hfloor
      _ = (comparisonFloor N (N - (k + 1)) : ℤ) := by rw [hm_eq]
  have hallow : allowance N k g ≤ 5 + 19 * (k : ℤ) + g / 2 := by
    apply allowance_upper N (by omega) k hk10 g lo
    have hnn : (0 : ℤ) ≤ ((13 * (10 - k) : ℕ) : ℤ) := by positivity
    omega
  have hgdiv : 14 * (g / 2) ≤ 7 * g := by
    have hmul := Int.ediv_mul_le g (by decide : (2 : ℤ) ≠ 0)
    nlinarith [hmul]
  have hLHS_le :
      7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
        - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
      7 * (massConstant N - 4 * (11 * (N : ℤ) - 11 * (k : ℤ) - 419)
        - payPerDeletion N * ((k : ℤ) + 1) + 2 * (5 + 19 * (k : ℤ))) + 7 * g := by
    nlinarith [hfloor', hallow, hgdiv]
  let q4 : ℕ := N / 4
  let q5 : ℕ := N / 5
  have hq4hi : 4 * ((q4 : ℕ) : ℤ) ≤ (N : ℤ) := by
    dsimp [q4]
    have h := Int.ediv_mul_le (N : ℤ) (by decide : (4 : ℤ) ≠ 0)
    nlinarith
  have hq4lo : (N : ℤ) ≤ 4 * ((q4 : ℕ) : ℤ) + 3 := by
    have h := Nat.div_add_mod N 4
    have hmod := Nat.mod_lt N (by decide : 0 < 4)
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
    dsimp [q4]
    push_cast at hcast ⊢
    have hmodI : ((N % 4 : ℕ) : ℤ) ≤ 3 := by
      have : N % 4 ≤ 3 := by omega
      exact_mod_cast this
    linarith
  have hq5hi : 5 * ((q5 : ℕ) : ℤ) ≤ (N : ℤ) := by
    dsimp [q5]
    have h := Int.ediv_mul_le (N : ℤ) (by decide : (5 : ℤ) ≠ 0)
    nlinarith
  have hq5lo : (N : ℤ) ≤ 5 * ((q5 : ℕ) : ℤ) + 4 := by
    have h := Nat.div_add_mod N 5
    have hmod := Nat.mod_lt N (by decide : 0 < 5)
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
    dsimp [q5]
    push_cast at hcast ⊢
    have hmodI : ((N % 5 : ℕ) : ℤ) ≤ 4 := by
      have : N % 5 ≤ 4 := by omega
      exact_mod_cast this
    linarith
  have hWeq : widthScale N = (q4 : ℤ) := by
    dsimp [widthScale, q4]
  have hDeq : deletionDepthBase N = (q4 : ℤ) + 2 := by
    dsimp [deletionDepthBase, q4]
  have hPeq : payPerDeletion N = 2 * ((q4 : ℤ) + 2) := by
    dsimp [payPerDeletion, q4]
  have hMeq : massConstant N = 4 * (5 * (N : ℤ) - 1) := by
    simp [massConstant, baseAllowance]
  have hAeq : (activeBase N : ℤ) = 2 * (q5 : ℤ) + 1 := by
    dsimp [activeBase, q5]
  have hChEq : cutoffHigh N = 4 * (2 * (q5 : ℤ) + 1) - 1 := by
    dsimp [cutoffHigh]
    rw [hAeq]
  have hClEq : cutoffLow N = 2 * (2 * (q5 : ℤ) + 1) + 3 := by
    dsimp [cutoffLow]
    rw [hAeq]
  have hN76I : (76 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN
  have hk0 : (0 : ℤ) ≤ (k : ℤ) := by positivity
  have hkI10 : (k : ℤ) ≤ 10 := by exact_mod_cast hk10
  have hcore :
      7 * (massConstant N - 4 * (11 * (N : ℤ) - 11 * (k : ℤ) - 419)
        - payPerDeletion N * ((k : ℤ) + 1) + 2 * (5 + 19 * (k : ℤ))) ≤
      3 * ((activeBase N : ℤ) + (k : ℤ)) +
        widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) -
        (if k ≤ 9 then cutoffHigh N else cutoffLow N) := by
    by_cases hk9 : k ≤ 9
    · rw [if_pos hk9, hMeq, hPeq, hWeq, hDeq, hAeq, hChEq]
      have hk9I : (k : ℤ) ≤ 9 := by exact_mod_cast hk9
      nlinarith [hq4hi, hq4lo, hq5hi, hq5lo, hN76I, hk0, hkI10, hk9I]
    · have hk_eq : k = 10 := by omega
      have hk9' : ¬ k ≤ 9 := hk9
      subst hk_eq
      rw [if_neg hk9', hMeq, hPeq, hWeq, hDeq, hAeq, hClEq]
      nlinarith [hq4hi, hq4lo, hq5hi, hq5lo, hN76I]
  have hRHS :
      3 * ((activeBase N : ℤ) + (k : ℤ)) +
        widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
        7 * g - (if k ≤ 9 then cutoffHigh N else cutoffLow N) =
      (3 * ((activeBase N : ℤ) + (k : ℤ)) +
        widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) -
        (if k ≤ 9 then cutoffHigh N else cutoffLow N)) + 7 * g := by ring
  rw [hRHS]
  exact le_trans hLHS_le (by linarith [hcore])

/-- The derived constants agree with the order-67 values. -/
theorem allowance_constants_at_67 :
    activeBase 67 = 27 ∧ denominatorOffset 67 = 28 ∧ slackIncrement 67 = 13 ∧
      baseAllowance 67 = 5 ∧ maxDeletionDepth 67 = 10 ∧ maxDebt 67 = 215 ∧
      massConstant 67 = 1336 ∧ payPerDeletion 67 = 36 ∧ widthScale 67 = 16 ∧
      cutoffHigh 67 = 107 ∧ cutoffLow 67 = 57 ∧ deletionDepthBase 67 = 18 := by
  decide

/-- Sanity check for `N = 67`: the generalized inequality has the same shape as
the original `Allowance.allowance_bound` inequality. -/
theorem allowance_bound_reduces (k : ℕ) (g : ℤ) (hk : k ≤ 10) (lo : 0 ≤ g)
    (hi : g ≤ 215) :
    (7 * (massConstant 67 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
        - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (activeBase 67 + (k : ℤ)) +
        widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
        7 * g -
        (if k ≤ 9 then cutoffHigh 67 else cutoffLow 67)) ↔
    (7 * (1336 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
        - 36 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (27 + (k : ℤ)) + 16 * (18 + 8 * (k : ℤ)) + 7 * g -
        (if k ≤ 9 then 107 else 57)) := by
  simp [massConstant, baseAllowance, payPerDeletion, activeBase, widthScale, deletionDepthBase,
    cutoffHigh, cutoffLow]

set_option maxHeartbeats 12000000

/-- Corollary: the `N = 67` instance of `allowance_bound` holds, by the same
finite enumeration as the order-67 proof. -/
theorem allowance_bound_at_67 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 67)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 67) :
    7 * (massConstant 67 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
      - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
    3 * (activeBase 67 + (k : ℤ)) +
      widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 67 else cutoffLow 67) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 215 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 216).all fun b =>
      decide (7 * (massConstant 67 - 4 * (comparisonFloor 67 (67 - (i + 1)) : ℤ)
          - payPerDeletion 67 * ((i : ℤ) + 1) + 2 * allowance 67 i b) ≤
        3 * (activeBase 67 + (i : ℤ)) +
          widthScale 67 * (deletionDepthBase 67 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 67 else cutoffLow 67))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 68`: the generalized inequality also holds
    for the next order, with the derived constants. -/
theorem allowance_bound_at_68 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 68)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 68) :
    7 * (massConstant 68 - 4 * (comparisonFloor 68 (68 - (k + 1)) : ℤ)
      - payPerDeletion 68 * ((k : ℤ) + 1) + 2 * allowance 68 k g) ≤
    3 * (activeBase 68 + (k : ℤ)) +
      widthScale 68 * (deletionDepthBase 68 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 68 else cutoffLow 68) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 220 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 221).all fun b =>
      decide (7 * (massConstant 68 - 4 * (comparisonFloor 68 (68 - (i + 1)) : ℤ)
          - payPerDeletion 68 * ((i : ℤ) + 1) + 2 * allowance 68 i b) ≤
        3 * (activeBase 68 + (i : ℤ)) +
          widthScale 68 * (deletionDepthBase 68 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 68 else cutoffLow 68))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

/-- Restricted enumeration for `N = 69`: the corrected comparison floor makes
    the first previously failing order pass (depth 0–10, debt 0–225). -/
theorem allowance_bound_at_69 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 69)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 69) :
    7 * (massConstant 69 - 4 * (comparisonFloor 69 (69 - (k + 1)) : ℤ)
      - payPerDeletion 69 * ((k : ℤ) + 1) + 2 * allowance 69 k g) ≤
    3 * (activeBase 69 + (k : ℤ)) +
      widthScale 69 * (deletionDepthBase 69 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 69 else cutoffLow 69) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 225 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 226).all fun b =>
      decide (7 * (massConstant 69 - 4 * (comparisonFloor 69 (69 - (i + 1)) : ℤ)
          - payPerDeletion 69 * ((i : ℤ) + 1) + 2 * allowance 69 i b) ≤
        3 * (activeBase 69 + (i : ℤ)) +
          widthScale 69 * (deletionDepthBase 69 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 69 else cutoffLow 69))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 70`: the next order also passes with the
    corrected comparison floor (depth 0–10, debt 0–220). -/
theorem allowance_bound_at_70 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 70)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 70) :
    7 * (massConstant 70 - 4 * (comparisonFloor 70 (70 - (k + 1)) : ℤ)
      - payPerDeletion 70 * ((k : ℤ) + 1) + 2 * allowance 70 k g) ≤
    3 * (activeBase 70 + (k : ℤ)) +
      widthScale 70 * (deletionDepthBase 70 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 70 else cutoffLow 70) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 220 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 221).all fun b =>
      decide (7 * (massConstant 70 - 4 * (comparisonFloor 70 (70 - (i + 1)) : ℤ)
          - payPerDeletion 70 * ((i : ℤ) + 1) + 2 * allowance 70 i b) ≤
        3 * (activeBase 70 + (i : ℤ)) +
          widthScale 70 * (deletionDepthBase 70 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 70 else cutoffLow 70))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 71` (depth 0–10, debt 0–225). -/
theorem allowance_bound_at_71 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 71)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 71) :
    7 * (massConstant 71 - 4 * (comparisonFloor 71 (71 - (k + 1)) : ℤ)
      - payPerDeletion 71 * ((k : ℤ) + 1) + 2 * allowance 71 k g) ≤
    3 * (activeBase 71 + (k : ℤ)) +
      widthScale 71 * (deletionDepthBase 71 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 71 else cutoffLow 71) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 225 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 226).all fun b =>
      decide (7 * (massConstant 71 - 4 * (comparisonFloor 71 (71 - (i + 1)) : ℤ)
          - payPerDeletion 71 * ((i : ℤ) + 1) + 2 * allowance 71 i b) ≤
        3 * (activeBase 71 + (i : ℤ)) +
          widthScale 71 * (deletionDepthBase 71 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 71 else cutoffLow 71))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 72`: the `eraseStep` tail fixes the old
    first failure at `k = 0, g = 0` (depth 0–10, debt 0–230). -/
theorem allowance_bound_at_72 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 72)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 72) :
    7 * (massConstant 72 - 4 * (comparisonFloor 72 (72 - (k + 1)) : ℤ)
      - payPerDeletion 72 * ((k : ℤ) + 1) + 2 * allowance 72 k g) ≤
    3 * (activeBase 72 + (k : ℤ)) +
      widthScale 72 * (deletionDepthBase 72 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 72 else cutoffLow 72) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 230 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 231).all fun b =>
      decide (7 * (massConstant 72 - 4 * (comparisonFloor 72 (72 - (i + 1)) : ℤ)
          - payPerDeletion 72 * ((i : ℤ) + 1) + 2 * allowance 72 i b) ≤
        3 * (activeBase 72 + (i : ℤ)) +
          widthScale 72 * (deletionDepthBase 72 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 72 else cutoffLow 72))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 73` (depth 0–10, debt 0–235). -/
theorem allowance_bound_at_73 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 73)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 73) :
    7 * (massConstant 73 - 4 * (comparisonFloor 73 (73 - (k + 1)) : ℤ)
      - payPerDeletion 73 * ((k : ℤ) + 1) + 2 * allowance 73 k g) ≤
    3 * (activeBase 73 + (k : ℤ)) +
      widthScale 73 * (deletionDepthBase 73 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 73 else cutoffLow 73) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 235 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 236).all fun b =>
      decide (7 * (massConstant 73 - 4 * (comparisonFloor 73 (73 - (i + 1)) : ℤ)
          - payPerDeletion 73 * ((i : ℤ) + 1) + 2 * allowance 73 i b) ≤
        3 * (activeBase 73 + (i : ℤ)) +
          widthScale 73 * (deletionDepthBase 73 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 73 else cutoffLow 73))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 74` (depth 0–10, debt 0–240). -/
theorem allowance_bound_at_74 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 74)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 74) :
    7 * (massConstant 74 - 4 * (comparisonFloor 74 (74 - (k + 1)) : ℤ)
      - payPerDeletion 74 * ((k : ℤ) + 1) + 2 * allowance 74 k g) ≤
    3 * (activeBase 74 + (k : ℤ)) +
      widthScale 74 * (deletionDepthBase 74 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 74 else cutoffLow 74) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 240 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 241).all fun b =>
      decide (7 * (massConstant 74 - 4 * (comparisonFloor 74 (74 - (i + 1)) : ℤ)
          - payPerDeletion 74 * ((i : ℤ) + 1) + 2 * allowance 74 i b) ≤
        3 * (activeBase 74 + (i : ℤ)) +
          widthScale 74 * (deletionDepthBase 74 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 74 else cutoffLow 74))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

set_option maxHeartbeats 12000000

/-- Restricted enumeration for `N = 75` (depth 0–10, debt 0–235). -/
theorem allowance_bound_at_75 (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 75)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 75) :
    7 * (massConstant 75 - 4 * (comparisonFloor 75 (75 - (k + 1)) : ℤ)
      - payPerDeletion 75 * ((k : ℤ) + 1) + 2 * allowance 75 k g) ≤
    3 * (activeBase 75 + (k : ℤ)) +
      widthScale 75 * (deletionDepthBase 75 + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh 75 else cutoffLow 75) := by
  have hk' : k ≤ 10 := by simpa [maxDeletionDepth, slackIncrement, baseAllowance] using hk
  have hi' : g ≤ 235 := by simpa [maxDebt, baseAllowance, activeBase] using hi
  have scan : (List.range 11).all (fun i => (List.range 236).all fun b =>
      decide (7 * (massConstant 75 - 4 * (comparisonFloor 75 (75 - (i + 1)) : ℤ)
          - payPerDeletion 75 * ((i : ℤ) + 1) + 2 * allowance 75 i b) ≤
        3 * (activeBase 75 + (i : ℤ)) +
          widthScale 75 * (deletionDepthBase 75 + 8 * (i : ℤ)) +
          7 * b -
          (if i ≤ 9 then cutoffHigh 75 else cutoffLow 75))) = true := by
    decide +kernel
  have t := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp scan k
      (List.mem_range.mpr (by omega))) g.toNat (List.mem_range.mpr (by omega)))
  rwa [Int.toNat_of_nonneg lo] at t

/-- Parametric bound.  This mirrors `Allowance.allowance_bound`, with the
order-67 constants replaced by the derived functions above.  The range
`N ≥ 76` is proved analytically from the closed-form comparison-floor tail
and the allowance induction bound; the finite base `N = 67, …, 75` reuses
the checked restricted enumerations. -/
theorem allowance_bound (N : ℕ) (hn : 67 ≤ N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k ≤ 9 then cutoffHigh N else cutoffLow N) := by
  by_cases hle : N ≤ 75
  · interval_cases N
    · exact allowance_bound_at_67 k g hk lo hi
    · exact allowance_bound_at_68 k g hk lo hi
    · exact allowance_bound_at_69 k g hk lo hi
    · exact allowance_bound_at_70 k g hk lo hi
    · exact allowance_bound_at_71 k g hk lo hi
    · exact allowance_bound_at_72 k g hk lo hi
    · exact allowance_bound_at_73 k g hk lo hi
    · exact allowance_bound_at_74 k g hk lo hi
    · exact allowance_bound_at_75 k g hk lo hi
  · exact allowance_bound_ge_76 N (by omega) k g hk lo hi

end Erdos151.GeneralAllowance