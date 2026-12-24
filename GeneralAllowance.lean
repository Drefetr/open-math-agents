import Mathlib
import GeneralContactEstimates

/-! # Parametric allowance interface

This module generalizes the recurrence in `order67_lean/master/Allowance.lean`.
Every constant is derived from the actual safe-set cap
`C = safeSetCap N = H N - 1` and the live-deletion walk:

* `activeBase N = 2 * C + 1` is the early witness floor (27 at order 67);
* `denominatorOffset N = 2 * C + 2` is the individual late witness floor
  `2C + 2` (28 at order 67);
* `baseAllowance N = C - 8` is the unfilled debt coefficient `C - 8 - b`
  (5 at order 67);
* `slackIncrement N = C = (C - 8) + 8` is the debt coefficient plus the
  witness minimum-degree floor eight (13 at order 67);
* the deletion-depth bound `C - 3`;
* `liveSupportReserve N = 2 * C + 17` is the cap-derived support budget
  (43 at order 67), and `maxDebt N = (C - 8) * liveSupportReserve N`
  (215 at order 67);
* `massCoefficient N = (C - 3) / 2` is the cap-compatible mass/width
  coefficient (5 at order 67).  It is half the deletion-depth budget and
  therefore never exceeds the triangle-free average degree cap `C / 2`;
  `massConstant N = 4 * (massCoefficient N * N - 1)` is still `1336` at
  order 67.  The earlier use of the unfilled-debt coefficient `C - 8` here
  exceeded `C / 2` for `C ≥ 17`, so no genuine comparison floor could pay
  the mass term at `N = R(3,C+1)`;
* `deletionDepthBase N = 2 * C - 8` is the cap width coefficient
  (18 at order 67) and `payPerDeletion N = 2 * deletionDepthBase N`
  (36 at order 67);
* `widthScale N = 2 * 8 = 16` is twice the witness minimum degree;
* `cutoffHigh N = 4 * activeBase N - 1` and
  `cutoffLow N = 2 * activeBase N + 3` (107 and 57 at order 67);
* `certifiedFloor C m` is a certified comparison-floor interface: the
  order-67 table `strong13Table` is preserved exactly at `C = 13` (and is
  continued beyond order `67` by the `eraseStep` tail `strong13Tail`), with
  monotonicity and the lower bounds consumed by `allowance_bound` exposed in
  the explicit `CertifiedFloor` predicate.  The canonical instance
  `strong13Floor` supplies the table at `C = 13` and the cap-linear lower
  bound for `C ≥ 14`.

The recurrence upper bound and the parametric inequality `allowance_bound`
are proved for every `N` with `13 ≤ C`.  The `C = 13` branch reduces to the
finite order-67 table check (all `0 ≤ k ≤ 10`, `0 ≤ g ≤ 215`) using the
certified monotonicity/growth of the floor; the `C ≥ 14` branch uses the
certified lower bound.  The `N = 67, …, 75` corollaries record exact cap-13
specializations under `H N = 14`.
-/
namespace Erdos151.GeneralAllowance

set_option linter.unusedVariables false

/-- Local copy of the Ramsey-size bound `H n ≤ n`. -/
theorem H_le_allowance (n : ℕ) : Erdos151.H n ≤ n := by
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨S, hS⟩ := hk ⊥ (SimpleGraph.cliqueFree_bot (by decide : 2 ≤ 3))
    simpa [hS.card_eq] using Finset.card_le_univ S

/-- The actual safe-set cap `C = H N - 1`. -/
noncomputable def safeCap (N : ℕ) : ℕ :=
  Erdos151.GeneralContactEstimates.safeSetCap N

/-- The safe-set cap is at most `N - 1`. -/
theorem safeCap_le_sub_one (N : ℕ) : safeCap N ≤ N - 1 := by
  have h := H_le_allowance N
  unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
  omega

/-- Derived active-order base: the early witness floor `2C + 1`. -/
noncomputable def activeBase (N : ℕ) : ℕ := 2 * safeCap N + 1

/-- Derived denominator offset: the individual late witness floor `2C + 2`. -/
noncomputable def denominatorOffset (N : ℕ) : ℕ := activeBase N + 1

/-- Derived base (live) allowance: the unfilled debt coefficient `C - 8`. -/
noncomputable def baseAllowanceNat (N : ℕ) : ℕ := safeCap N - 8

/-- Signed base allowance `C - 8`. -/
noncomputable def baseAllowance (N : ℕ) : ℤ := (baseAllowanceNat N : ℤ)

/-- Derived slack increment: the debt coefficient plus witness degree eight,
which is exactly `C`. -/
noncomputable def slackIncrement (N : ℕ) : ℕ := safeCap N

/-- Deletion-depth bound `C - 3` from the live-deletion walk. -/
noncomputable def maxDeletionDepth (N : ℕ) : ℕ := slackIncrement N - 3

/-- Conservative cap-derived live-support budget `2C + 17`. -/
noncomputable def liveSupportReserve (N : ℕ) : ℕ := 2 * safeCap N + 17

/-- Generalized allowance recurrence.  The first argument is the graph order
`N`, the second is the deletion depth. -/
noncomputable def allowance (N : ℕ) : ℕ → ℤ → ℤ
  | 0, g => baseAllowance N + g / (activeBase N : ℤ)
  | k + 1, g =>
      let u := g / ((denominatorOffset N + k) : ℤ)
      2 * u + allowance N k (g + (slackIncrement N : ℤ) - 2 * u)

/-- Cap-indexed form of the recurrence.  Unlike `allowance N`, this depends
only on the safe-set cap `C = safeCap N`, which makes the order-67
comparison-floor check reusable at every host order carrying the same cap. -/
def allowanceCap (C : ℕ) : ℕ → ℤ → ℤ
  | 0, g => ((C - 8 : ℕ) : ℤ) + g / ((2 * C + 1 : ℕ) : ℤ)
  | k + 1, g =>
      let u := g / ((2 * C + 2 + k : ℕ) : ℤ)
      2 * u + allowanceCap C k (g + (C : ℤ) - 2 * u)

/-- The `N`-indexed recurrence is the cap-indexed recurrence at `safeCap N`. -/
theorem allowance_eq_cap (N : ℕ) (k : ℕ) (g : ℤ) :
    allowance N k g = allowanceCap (safeCap N) k g := by
  induction k generalizing g with
  | zero =>
      simp [allowance, allowanceCap, baseAllowance, baseAllowanceNat,
        activeBase]
  | succ k ih =>
      have hden : ((denominatorOffset N + k : ℕ) : ℤ) =
          ((2 * safeCap N + 2 + k : ℕ) : ℤ) := by
        unfold denominatorOffset activeBase
        push_cast
        ring
      have hsl : (slackIncrement N : ℤ) = (safeCap N : ℤ) := rfl
      change 2 * (g / ((denominatorOffset N + k : ℕ) : ℤ)) +
          allowance N k (g + (slackIncrement N : ℤ) -
            2 * (g / ((denominatorOffset N + k : ℕ) : ℤ))) =
        2 * (g / ((2 * safeCap N + 2 + k : ℕ) : ℤ)) +
          allowanceCap (safeCap N) k (g + (safeCap N : ℤ) -
            2 * (g / ((2 * safeCap N + 2 + k : ℕ) : ℤ)))
      rw [hden, hsl, ih]

/-- Base-case monotonicity in the debt/slack parameter. -/
theorem allowance0_mono (N : ℕ) (hn : 14 ≤ N) (g h : ℤ) (le : g ≤ h) :
    allowance N 0 g ≤ allowance N 0 h := by
  have pos : 0 < (activeBase N : ℤ) := by
    unfold activeBase
    positivity
  simp [allowance]
  exact Int.ediv_le_ediv pos le

/-- Pairwise allowance bound: a change of at most two in the debt/slack parameter
changes the allowance by at most two. -/
private theorem allowance_pair (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g h : ℤ)
    (le : g ≤ h) (hi : h ≤ g + 2) :
    allowance N k g ≤ allowance N k h ∧
      allowance N k h ≤ allowance N k g + 2 := by
  induction k generalizing g h with
  | zero =>
      have pos : 0 < (activeBase N : ℤ) := by
        unfold activeBase
        positivity
      simp only [allowance]
      constructor
      · exact Int.add_le_add_left (Int.ediv_le_ediv pos le) (baseAllowance N)
      · have hle : h ≤ g + 2 * (activeBase N : ℤ) := by
          have hA : (1 : ℤ) ≤ (activeBase N : ℤ) := by
            simp [activeBase]
          omega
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
      · have := ih (g := g + s - 2 * (g / d)) (h := h + s - 2 * (h / d))
          (by omega) (by omega)
        omega
      · have := ih (g := h + s - 2 * (h / d)) (h := g + s - 2 * (g / d))
          (by omega) (by omega)
        omega

/-- General monotonicity of the allowance recurrence. -/
theorem allowance_mono (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g h : ℤ) (le : g ≤ h) :
    allowance N k g ≤ allowance N k h := by
  by_cases e : g = h
  · rw [e]
  exact Int.le_trans (allowance_pair N hn k g (g + 1) (by omega) (by omega)).1
    (allowance_mono N hn k (g + 1) h (by omega))
  termination_by (h - g).toNat
  decreasing_by omega

/-- Parametric deletion-step inequality. -/
theorem allowance_step (N : ℕ) (hn : 14 ≤ N) (k : ℕ) (g l : ℤ)
    (lt : l ≤ g / ((denominatorOffset N + k) : ℤ)) :
    2 * l + allowance N k (g + (slackIncrement N : ℤ) - 2 * l) ≤
      allowance N (k + 1) g := by
  by_cases e : l = g / ((denominatorOffset N + k) : ℤ)
  · rw [e, allowance]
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

/-- Derived debt bound `G(N) = (C - 8) * (2C + 17)`; at `C = 13` this is
`5 * 43 = 215`. -/
noncomputable def maxDebt (N : ℕ) : ℤ :=
  baseAllowance N * (liveSupportReserve N : ℤ)

/-- Cap-compatible mass/width coefficient: half the deletion-depth budget
`C - 3`.  At `C = 13` this is `5`, matching the order-67 coefficient in
`massConstant 67 = 4 * (5 * 67 - 1) = 1336`.  Unlike the unfilled-debt
coefficient `C - 8`, it never exceeds the triangle-free average degree cap
`C / 2`, so the mass term cannot outgrow every genuine comparison floor. -/
noncomputable def massCoefficient (N : ℕ) : ℕ :=
  (safeCap N - 3) / 2

/-- Derived mass constant `4 * (massCoefficient N * N - 1)`; at order 67
this is still `4 * (5 * 67 - 1) = 1336`. -/
noncomputable def massConstant (N : ℕ) : ℤ :=
  4 * ((massCoefficient N : ℤ) * (N : ℤ) - 1)

/-- Derived cap width coefficient `2C - 8`; at `C = 13` this is `18`. -/
noncomputable def deletionDepthBase (N : ℕ) : ℤ :=
  2 * (safeCap N : ℤ) - 8

/-- Derived per-deletion payment `2 * (2C - 8)`; at `C = 13` this is `36`. -/
noncomputable def payPerDeletion (N : ℕ) : ℤ := 2 * deletionDepthBase N

/-- Twice the witness minimum degree eight; equals `16` at order 67. -/
def witnessDegreeFloor : ℕ := 8

/-- Derived width scale `2 * 8 = 16`. -/
noncomputable def widthScale (N : ℕ) : ℤ := 2 * (witnessDegreeFloor : ℤ)

/-- Derived high cutoff `4 * activeBase - 1`; at `C = 13` this is `107`. -/
noncomputable def cutoffHigh (N : ℕ) : ℤ := 4 * (activeBase N : ℤ) - 1

/-- Derived low cutoff `2 * activeBase + 3`; at `C = 13` this is `57`. -/
noncomputable def cutoffLow (N : ℕ) : ℤ := 2 * (activeBase N : ℤ) + 3

/-- The exact order-67 `strong13` comparison-floor table.  Entries are
indexed by the remaining order `m` (`0, …, 67`). -/
def strong13Table : List ℕ :=
  [0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,
   10,11,12,13,16,19,22,25,28,31,35,39,44,48,52,57,62,68,74,80,88,93,100,106,113,122,130,137,146,155,165,175,185,195,208,219,231,243,256,270,282,296,310,324,338]

/-- Tail continuation of the `strong13` comparison floor from order `67`
(the sharpest `eraseStep` continuation).  At `t = 0` this is the last table
entry `338`. -/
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
    calc c * (n - 2) + 2 * c = c * (n - 2) + c * 2 := by
          rw [Nat.mul_comm 2 c]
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

/-- Closed-form linear lower bound for the `eraseStep` tail: the tail starts
at `338` and each order step adds at least `11`. -/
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
        calc c * (n - 2) + 2 * c = c * (n - 2) + c * 2 := by
              rw [Nat.mul_comm 2 c]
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
      have h4 : c * (n - 2) + 11 * (n - 2) ≤ n * c + (n - 2) - 1 := by
        omega
      calc (338 + 11 * (t + 1)) * (n - 2)
          ≤ (c + 11) * (n - 2) := h1
        _ = c * (n - 2) + 11 * (n - 2) := h2
        _ ≤ n * c + (n - 2) - 1 := h4

/-- The canonical certified comparison floor.  At `C = 13` it is the exact
order-67 `strong13` table through remaining order `67`, continued by the
`eraseStep` tail beyond `67`; at `C ≥ 14` it is the cap-linear lower bound
used by the analytic allowance proof. -/
def strong13Floor (C m : ℕ) : ℕ :=
  if C = 13 then
    if m ≤ 67 then strong13Table.getD m 0
    else strong13Tail (m - 67)
  else
    ((C - 3) / 2) * (m + (C - 3))

/-- Certified comparison-floor interface.  For general cap `C`, the
inequality of `allowance_bound` is parameterised by any function satisfying
these fields rather than by a fixed tail formula. -/
structure CertifiedFloor (certifiedFloor : ℕ → ℕ → ℕ) : Prop where
  mono : ∀ C m₁ m₂, m₁ ≤ m₂ → certifiedFloor C m₁ ≤ certifiedFloor C m₂
  thirteen_eq : ∀ m, m ≤ 67 →
    certifiedFloor 13 m = strong13Table.getD m 0
  thirteen_tail : ∀ m, 67 < m →
    338 + 11 * (m - 67) ≤ certifiedFloor 13 m
  general_lower : ∀ C m, 14 ≤ C →
    ((C - 3) / 2) * (m + (C - 3)) ≤ certifiedFloor C m

/-- The order-67 table has length `68` (`m = 0, …, 67`). -/
theorem strong13Table_length : strong13Table.length = 68 := by decide

/-- The table is nondecreasing on its indexed range. -/
theorem strong13Table_mono_getD {a b : ℕ} (hab : a ≤ b) (hb : b ≤ 67) :
    strong13Table.getD a 0 ≤ strong13Table.getD b 0 := by
  have scan : ((List.range 68).all fun i =>
      (List.range 68).all fun j =>
        decide (i ≤ j → strong13Table.getD i 0 ≤ strong13Table.getD j 0)) = true := by
    decide +kernel
  have hia : a ∈ List.range 68 := List.mem_range.mpr (by omega)
  have hjb : b ∈ List.range 68 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp scan a hia
  have h2 := List.all_eq_true.mp h1 b hjb
  exact of_decide_eq_true h2 hab

/-- The table grows by at least five per remaining-order step on the range
`56, …, 67` used by the order-67 allowance bound. -/
theorem strong13Table_growth {m : ℕ} (hm1 : 56 ≤ m) (hm2 : m ≤ 66) :
    strong13Table.getD m 0 + 5 ≤ strong13Table.getD (m + 1) 0 := by
  interval_cases m <;> decide

/-- Iterated growth of the table entries on `[56, 67]`. -/
theorem strong13Table_growth_le {a b : ℕ} (ha : 56 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 67) :
    strong13Table.getD a 0 + 5 * (b - a) ≤ strong13Table.getD b 0 := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hbase ih =>
      have hb66 : b ≤ 66 := by omega
      have hstep := strong13Table_growth (m := b) (by omega) hb66
      have hnat : b + 1 - a = (b - a) + 1 := by omega
      rw [hnat, Nat.mul_add, Nat.mul_one]
      omega

/-- Entries `56, …, 67` lie below `5 * m + 9`. -/
theorem strong13Table_le_five_add {m : ℕ} (hm1 : 56 ≤ m) (hm2 : m ≤ 67) :
    strong13Table.getD m 0 ≤ 5 * m + 9 := by
  interval_cases m <;> decide

/-- Growth of any certified floor at `C = 13` from a table index `m₀ ≥ 56`. -/
theorem CertifiedFloor.growth_thirteen {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : CertifiedFloor certifiedFloor) {m₀ m : ℕ}
    (hm₀ : 56 ≤ m₀) (hm₀le : m₀ ≤ 67) (hle : m₀ ≤ m) :
    certifiedFloor 13 m₀ + 5 * (m - m₀) ≤ certifiedFloor 13 m := by
  by_cases hm : m ≤ 67
  · rw [hfloor.thirteen_eq m₀ hm₀le, hfloor.thirteen_eq m hm]
    exact strong13Table_growth_le hm₀ hle hm
  · have hm67 : 67 < m := by omega
    rw [hfloor.thirteen_eq m₀ hm₀le]
    have htail := hfloor.thirteen_tail m hm67
    have htab := strong13Table_le_five_add hm₀ hm₀le
    have hsub : m - m₀ + m₀ = m := Nat.sub_add_cancel hle
    have hcast : 338 + 11 * (m - 67) = 11 * m - 399 := by omega
    omega

/-- The canonical certified floor is monotone in the remaining order. -/
theorem strong13Floor_mono (C : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    strong13Floor C m₁ ≤ strong13Floor C m₂ := by
  by_cases hC : C = 13
  · subst C
    unfold strong13Floor
    rw [if_pos rfl]
    by_cases h2 : m₂ ≤ 67
    · have h1 : m₁ ≤ 67 := le_trans h h2
      rw [if_pos h1, if_pos h2]
      exact strong13Table_mono_getD h h2
    · by_cases h1 : m₁ ≤ 67
      · rw [if_pos h1, if_neg h2]
        have hle338 : strong13Table.getD m₁ 0 ≤ 338 := by
          calc strong13Table.getD m₁ 0
              ≤ strong13Table.getD 67 0 :=
                strong13Table_mono_getD h1 (by decide)
            _ = 338 := by decide
        have htail : 338 ≤ strong13Tail (m₂ - 67) := by
          have hm := strong13Tail_mono (a := 0) (b := m₂ - 67)
            (Nat.zero_le _)
          simpa [strong13Tail] using hm
        exact le_trans hle338 htail
      · rw [if_neg h1, if_neg h2]
        exact strong13Tail_mono (by omega)
  · simp only [strong13Floor, if_neg hC]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h _)

/-- The canonical floor satisfies the certified-interface obligations. -/
theorem strong13Floor_certified : CertifiedFloor strong13Floor where
  mono := fun C _ _ h => strong13Floor_mono C h
  thirteen_eq := by
    intro m hm
    unfold strong13Floor
    rw [if_pos rfl, if_pos hm]
  thirteen_tail := by
    intro m hm
    have hnot : ¬ m ≤ 67 := by omega
    unfold strong13Floor
    rw [if_pos rfl, if_neg hnot]
    exact strong13Tail_ge_closed (m - 67)
  general_lower := by
    intro C m hC
    have hne : C ≠ 13 := by omega
    unfold strong13Floor
    rw [if_neg hne]

/-- Order-67 cap value when `H 67 = 14`. -/
theorem safeCap_at_67 (hH : Erdos151.H 67 = 14) : safeCap 67 = 13 := by
  have h := Erdos151.GeneralContactEstimates.safeSetCap_at_67 hH
  simpa [safeCap] using h

/-- Base allowance is `C - 8` once `8 ≤ C`. -/
theorem baseAllowance_eq (N : ℕ) (hC : 8 ≤ safeCap N) :
    baseAllowance N = (safeCap N : ℤ) - 8 := by
  unfold baseAllowance baseAllowanceNat
  rw [Nat.cast_sub hC]
  norm_num

/-- The quotient cap `floor(3C/2)` used by the allowance induction. -/
noncomputable def quotientCap (N : ℕ) : ℕ := (3 * safeCap N) / 2

/-- Arithmetic identity for the quotient cap and the ceiling of `C / 2`. -/
theorem quotientCap_add_ceil_half_le (N : ℕ) :
    quotientCap N + (safeCap N + 1) / 2 ≤ 2 * safeCap N := by
  unfold quotientCap
  set C := safeCap N
  have h1 := Nat.div_add_mod (3 * C) 2
  have h2 := Nat.mod_lt (3 * C) (by decide : 0 < 2)
  have h3 := Nat.div_add_mod (C + 1) 2
  have h4 := Nat.mod_lt (C + 1) (by decide : 0 < 2)
  omega

/-- The quotient in one live-deletion step is at most `floor(3C/2)` on the
walk domain. -/
theorem quotient_le_cap (N k : ℕ) (g : ℤ) (hC : 13 ≤ safeCap N)
    (hg0 : 0 ≤ g)
    (hg : g ≤ maxDebt N + (safeCap N : ℤ) * (maxDeletionDepth N : ℤ)) :
    g / ((denominatorOffset N + k : ℕ) : ℤ) ≤ (quotientCap N : ℤ) := by
  set C := safeCap N with hCdef
  set q := quotientCap N with hqdef
  let d : ℤ := ((denominatorOffset N + k : ℕ) : ℤ)
  have hdpos : 0 < d := by
    simp [d, denominatorOffset, activeBase]
    omega
  have hdge : (2 * (C : ℤ) + 2) ≤ d := by
    simp [d, denominatorOffset, activeBase, C]
    omega
  have hq_hi_nat : 3 * C < 2 * (q + 1) := by
    have h := Nat.div_add_mod (3 * C) 2
    have hm := Nat.mod_lt (3 * C) (by decide : 0 < 2)
    simp only [q, quotientCap]
    omega
  have hq_hi : (3 * (C : ℤ)) < 2 * ((q : ℤ) + 1) := by
    exact_mod_cast hq_hi_nat
  have hbase : baseAllowance N = (C : ℤ) - 8 := by
    apply baseAllowance_eq
    omega
  have hmd : (maxDeletionDepth N : ℤ) = (C : ℤ) - 3 := by
    unfold maxDeletionDepth slackIncrement
    have hC8 : 3 ≤ C := by omega
    rw [Nat.cast_sub hC8]
    omega
  have hres : (liveSupportReserve N : ℤ) = 2 * (C : ℤ) + 17 := by
    unfold liveSupportReserve
    push_cast
    ring
  have hmax : maxDebt N = ((C : ℤ) - 8) * (2 * (C : ℤ) + 17) := by
    unfold maxDebt
    rw [hbase, hres]
  have hmd_nat : maxDeletionDepth N = C - 3 := rfl
  have hgpoly :
      g ≤ ((C : ℤ) - 8) * (2 * (C : ℤ) + 17) +
        (C : ℤ) * ((C : ℤ) - 3) := by
    rw [← hmax]
    calc g ≤ maxDebt N + (C : ℤ) * (maxDeletionDepth N : ℤ) := hg
      _ = maxDebt N + (C : ℤ) * ((C : ℤ) - 3) := by rw [hmd]
  have hlt : g < ((q : ℤ) + 1) * d := by
    have hdpos' : 0 ≤ (C : ℤ) - 8 := by omega
    have hmul : ((q : ℤ) + 1) * (2 * (C : ℤ) + 2) ≤ ((q : ℤ) + 1) * d := by
      apply mul_le_mul_of_nonneg_left hdge
      omega
    have hq1 : 3 * (C : ℤ) + 1 ≤ 2 * ((q : ℤ) + 1) := by omega
    have hprod : (3 * (C : ℤ) + 1) * (2 * (C : ℤ) + 2) ≤
        2 * (((q : ℤ) + 1) * d) := by
      have hval : (3 * (C : ℤ) + 1) * (2 * (C : ℤ) + 2) ≤
          2 * (((q : ℤ) + 1) * (2 * (C : ℤ) + 2)) := by
        nlinarith [hq1]
      have h2 : 2 * (((q : ℤ) + 1) * (2 * (C : ℤ) + 2)) ≤
          2 * (((q : ℤ) + 1) * d) := by nlinarith
      exact le_trans hval h2
    have hC13 : (13 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    nlinarith [hprod, hgpoly, hmul]
  have hu_lt : g / d < (q : ℤ) + 1 := by
    exact (Int.ediv_lt_iff_lt_mul hdpos).2 (by simpa [d] using hlt)
  change g / d ≤ (q : ℤ)
  omega

/-- Parametric upper bound for the allowance recurrence along the live-deletion
domain: `allowance N k g ≤ (C - 8) + 2Ck + g / 2`. -/
theorem allowance_upper (N : ℕ) (hC : 13 ≤ safeCap N) :
    ∀ k, k ≤ maxDeletionDepth N → ∀ g : ℤ, 0 ≤ g →
      g ≤ maxDebt N +
        (safeCap N : ℤ) * ((maxDeletionDepth N - k : ℕ) : ℤ) →
      allowance N k g ≤
        baseAllowance N + 2 * (safeCap N : ℤ) * (k : ℤ) + g / 2 := by
  intro k
  induction k with
  | zero =>
      intro hk g lo hi
      have hAd : 2 ≤ (activeBase N : ℤ) := by
        simp [activeBase]
        omega
      have hqnonneg : 0 ≤ g / (activeBase N : ℤ) :=
        Int.ediv_nonneg lo (by omega)
      have hmul := Int.ediv_mul_le g (by omega : (activeBase N : ℤ) ≠ 0)
      have hmono := Int.mul_le_mul_of_nonneg_left hAd hqnonneg
      have hle : (g / (activeBase N : ℤ)) * 2 ≤ g := by
        nlinarith [hmono, hmul]
      have hdiv : g / (activeBase N : ℤ) ≤ g / 2 :=
        (Int.le_ediv_iff_mul_le (by decide : (0 : ℤ) < 2)).2 hle
      simp only [allowance, Nat.cast_zero, mul_zero, add_zero]
      omega
  | succ k ih =>
      intro hk g lo hi
      have hk_le : k ≤ maxDeletionDepth N := by omega
      let C : ℕ := safeCap N
      let md : ℕ := maxDeletionDepth N
      let d : ℤ := (denominatorOffset N + k : ℕ)
      let u : ℤ := g / d
      have hdpos : 0 < d := by
        simp [d, denominatorOffset, activeBase]
        omega
      have hd2 : 2 ≤ d := by
        simp [d, denominatorOffset, activeBase]
        omega
      have hu_nonneg : 0 ≤ u := Int.ediv_nonneg lo (by omega)
      have hmd_le : md - (k + 1) ≤ md := Nat.sub_le _ _
      have hgmax : g ≤ maxDebt N + (C : ℤ) * (md : ℤ) := by
        have h1 : g ≤ maxDebt N + (C : ℤ) * ((md - (k + 1) : ℕ) : ℤ) := hi
        have h2 : ((md - (k + 1) : ℕ) : ℤ) ≤ (md : ℤ) := by exact_mod_cast hmd_le
        have h3 : (0 : ℤ) ≤ (C : ℤ) := by positivity
        nlinarith
      have hu_cap : u ≤ (quotientCap N : ℤ) := by
        apply quotient_le_cap N k g (by simpa [C] using hC) lo
        simpa [C, md] using hgmax
      have hmul := Int.ediv_mul_le g (by omega : d ≠ 0)
      have hdu : u * 2 ≤ g := by
        have h := Int.mul_le_mul_of_nonneg_left hd2 hu_nonneg
        have h' : u * 2 ≤ u * d := by simpa [mul_comm] using h
        exact le_trans h' hmul
      have hx_nonneg : 0 ≤ g + (slackIncrement N : ℤ) - 2 * u := by
        have hs : 0 ≤ (slackIncrement N : ℤ) := by positivity
        omega
      have hx_hi : g + (slackIncrement N : ℤ) - 2 * u ≤
          maxDebt N + (C : ℤ) * ((md - k : ℕ) : ℤ) := by
        have hs : (slackIncrement N : ℤ) = (C : ℤ) := rfl
        have hsub : ((md - (k + 1) + 1 : ℕ) : ℤ) = ((md - k : ℕ) : ℤ) := by
          have hkn : k + 1 ≤ md := hk
          have hnat : md - (k + 1) + 1 = md - k := by omega
          exact_mod_cast hnat
        rw [hs]
        have h1 : g + (C : ℤ) ≤
            maxDebt N + (C : ℤ) * ((md - (k + 1) : ℕ) : ℤ) + (C : ℤ) := by
          linarith [hi]
        have h2 : maxDebt N + (C : ℤ) * ((md - (k + 1) : ℕ) : ℤ) + (C : ℤ) =
            maxDebt N + (C : ℤ) * (((md - (k + 1) + 1 : ℕ)) : ℤ) := by
          push_cast; ring
        calc g + (C : ℤ) - 2 * u ≤ g + (C : ℤ) := by omega
          _ ≤ maxDebt N + (C : ℤ) * ((md - (k + 1) : ℕ) : ℤ) + (C : ℤ) := h1
          _ = maxDebt N + (C : ℤ) * ((md - k : ℕ) : ℤ) := by rw [h2, hsub]
      have hprev := ih hk_le (g + (slackIncrement N : ℤ) - 2 * u)
        hx_nonneg hx_hi
      have hs_eq : (slackIncrement N : ℤ) = (C : ℤ) := rfl
      have hxdiv : (g + (slackIncrement N : ℤ) - 2 * u) / 2 =
          (g + (C : ℤ)) / 2 - u := by
        rw [hs_eq]
        have hrew : g + (C : ℤ) - 2 * u = (g + (C : ℤ)) + (-u) * 2 := by ring
        rw [hrew, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
        ring
      have hhalf : (g + (C : ℤ)) / 2 ≤
          g / 2 + (((C + 1) / 2 : ℕ) : ℤ) := by
        let K : ℤ := (((C + 1) / 2 : ℕ) : ℤ)
        have hK_le : (C : ℤ) ≤ 2 * K := by
          have hmod := Nat.div_add_mod (C + 1) 2
          have hmodlt := Nat.mod_lt (C + 1) (by decide : 0 < 2)
          have hcast := congrArg (fun x : ℕ => (x : ℤ)) hmod
          push_cast at hcast
          dsimp [K]
          omega
        have htarget : (g + (C : ℤ)) / 2 ≤ (g + 2 * K) / 2 := by
          apply Int.ediv_le_ediv (by decide : (0 : ℤ) < 2)
          omega
        have hcalc : (g + 2 * K) / 2 = g / 2 + K := by
          have hrew : g + 2 * K = g + K * 2 := by ring
          rw [hrew, Int.add_mul_ediv_right _ _ (by decide : (2 : ℤ) ≠ 0)]
        rw [hcalc] at htarget
        exact htarget
      have hqceil := quotientCap_add_ceil_half_le N
      have hqceilI : (quotientCap N : ℤ) + (((C + 1) / 2 : ℕ) : ℤ) ≤ 2 * (C : ℤ) := by
        exact_mod_cast hqceil
      have hcombine :
          2 * u + allowance N k (g + (slackIncrement N : ℤ) - 2 * u) ≤
            baseAllowance N + 2 * (C : ℤ) * ((k + 1 : ℕ) : ℤ) + g / 2 := by
        rw [hxdiv] at hprev
        rw [show allowance N k (g + (slackIncrement N : ℤ) - 2 * u) =
            allowance N k (g + (C : ℤ) - 2 * u) from by rw [hs_eq]] at hprev
        have hkcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
        rw [hkcast]
        have hsum : 2 * u + allowance N k (g + (C : ℤ) - 2 * u) ≤
            2 * u + (baseAllowance N + 2 * (C : ℤ) * (k : ℤ) +
              ((g + (C : ℤ)) / 2 - u)) := by
          linarith [hprev]
        calc 2 * u + allowance N k (g + (slackIncrement N : ℤ) - 2 * u)
            ≤ 2 * u + (baseAllowance N + 2 * (C : ℤ) * (k : ℤ) +
                ((g + (C : ℤ)) / 2 - u)) := hsum
          _ = baseAllowance N + 2 * (C : ℤ) * (k : ℤ) + u +
                (g + (C : ℤ)) / 2 := by ring
          _ ≤ baseAllowance N + 2 * (C : ℤ) * (k : ℤ) + (quotientCap N : ℤ) +
                (g / 2 + (((C + 1) / 2 : ℕ) : ℤ)) := by
              linarith [hu_cap, hhalf]
          _ ≤ baseAllowance N + 2 * (C : ℤ) * (k : ℤ) + (C : ℤ) + (C : ℤ) + g / 2 := by
              linarith [hqceilI]
          _ = baseAllowance N + 2 * (C : ℤ) * ((k : ℤ) + 1) + g / 2 := by ring
      change 2 * (g / d) + allowance N k
          (g + (slackIncrement N : ℤ) - 2 * (g / d)) ≤
        baseAllowance N + 2 * (C : ℤ) * ((k + 1 : ℕ) : ℤ) + g / 2
      simpa [u, d] using hcombine

set_option maxHeartbeats 12000000 in
/-- Finite verification of the order-67 `strong13` comparison table with the
cap-derived recurrence: all `2376` cases `0 ≤ k ≤ 10`, `0 ≤ g ≤ 215`. -/
private theorem allowance_bound_cap13_at_67_scan :
    (List.range 11).all (fun i => (List.range 216).all fun b =>
      decide (7 * (1336 - 4 * (strong13Table.getD (67 - (i + 1)) 0 : ℤ)
        - 36 * ((i : ℤ) + 1) + 2 * allowanceCap 13 i b) ≤
        3 * ((27 : ℤ) + (i : ℤ)) + 16 * ((18 : ℤ) + 8 * (i : ℤ)) + 7 * b -
          (if i < 10 then (107 : ℤ) else 57))) = true := by
  decide +kernel

/-- Extracted form of the order-67 table check for arbitrary `k` and `g`. -/
theorem allowance_bound_cap13_at_67 (k : ℕ) (g : ℤ) (hk : k ≤ 10)
    (lo : 0 ≤ g) (hi : g ≤ 215) :
    7 * (1336 - 4 * (strong13Table.getD (67 - (k + 1)) 0 : ℤ)
      - 36 * ((k : ℤ) + 1) + 2 * allowanceCap 13 k g) ≤
    3 * ((27 : ℤ) + (k : ℤ)) + 16 * ((18 : ℤ) + 8 * (k : ℤ)) + 7 * g -
      (if k < 10 then (107 : ℤ) else 57) := by
  have hmemk : k ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hmemg : g.toNat ∈ List.range 216 := List.mem_range.mpr (by omega)
  have h1 := List.all_eq_true.mp allowance_bound_cap13_at_67_scan k hmemk
  have h2 := List.all_eq_true.mp h1 g.toNat hmemg
  have h3 := of_decide_eq_true h2
  have hg : ((g.toNat : ℕ) : ℤ) = g := Int.toNat_of_nonneg lo
  simpa [hg] using h3

set_option maxHeartbeats 2000000 in
/-- Cap-13 branch of the allowance bound: the exact `strong13` table makes
the inequality hardest at `N = 67`; increasing `N` adds at least five edges
per new vertex to the comparison floor while the mass grows by only `4 * 5`
per vertex. -/
private theorem allowance_bound_cap13
    {certifiedFloor : ℕ → ℕ → ℕ} (hfloor : CertifiedFloor certifiedFloor)
    (N : ℕ) (hn : 67 ≤ N) (hCap13 : safeCap N = 13)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth N)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N -
        4 * (certifiedFloor (safeCap N) (N - (k + 1)) : ℤ) -
      payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) := by
  have hA : activeBase N = 27 := by unfold activeBase; rw [hCap13]
  have hD : denominatorOffset N = 28 := by
    unfold denominatorOffset; rw [hA]
  have hS : slackIncrement N = 13 := by unfold slackIncrement; exact hCap13
  have hMd : maxDeletionDepth N = 10 := by
    unfold maxDeletionDepth; rw [hS]
  have hDebt : maxDebt N = 215 := by
    unfold maxDebt baseAllowance baseAllowanceNat liveSupportReserve
    rw [hCap13]
    norm_num
  have hPay : payPerDeletion N = 36 := by
    unfold payPerDeletion deletionDepthBase
    rw [hCap13]
    norm_num
  have hWidth : widthScale N = 16 := by
    unfold widthScale witnessDegreeFloor
    norm_num
  have hDel : deletionDepthBase N = 18 := by
    unfold deletionDepthBase
    rw [hCap13]
    norm_num
  have hCutH : cutoffHigh N = 107 := by
    unfold cutoffHigh
    rw [hA]
    norm_num
  have hCutL : cutoffLow N = 57 := by
    unfold cutoffLow
    rw [hA]
    norm_num
  have hMass : massConstant N = 1336 + 20 * ((N - 67 : ℕ) : ℤ) := by
    unfold massConstant massCoefficient
    rw [hCap13]
    have hNcast : (N : ℤ) = 67 + ((N - 67 : ℕ) : ℤ) := by
      have h := Nat.sub_add_cancel hn
      have hcast := congrArg (fun x : ℕ => (x : ℤ)) h
      push_cast at hcast ⊢
      linarith
    rw [hNcast]
    norm_num
    ring
  have hk10 : k ≤ 10 := by simpa [hMd] using hk
  have hi215 : g ≤ 215 := by simpa [hDebt] using hi
  have h67 := allowance_bound_cap13_at_67 k g hk10 lo hi215
  have hm_eq : N - (k + 1) = (67 - (k + 1)) + (N - 67) := by omega
  have hm0_ge : 56 ≤ 67 - (k + 1) := by omega
  have hm0_le : 67 - (k + 1) ≤ 67 := by omega
  have hle_m : 67 - (k + 1) ≤ N - (k + 1) := by omega
  have hgrowth := hfloor.growth_thirteen hm0_ge hm0_le hle_m
  have hdiff : (N - (k + 1)) - (67 - (k + 1)) = N - 67 := by omega
  rw [hdiff] at hgrowth
  have hgrowthI :
      ((certifiedFloor 13 (67 - (k + 1)) : ℕ) : ℤ) +
          5 * ((N - 67 : ℕ) : ℤ) ≤
        (certifiedFloor 13 (N - (k + 1)) : ℤ) := by
    exact_mod_cast hgrowth
  have hfloor_m0 : certifiedFloor 13 (67 - (k + 1)) =
      strong13Table.getD (67 - (k + 1)) 0 :=
    hfloor.thirteen_eq _ hm0_le
  have hgrowthI' :
      (strong13Table.getD (67 - (k + 1)) 0 : ℤ) +
          5 * ((N - 67 : ℕ) : ℤ) ≤
        (certifiedFloor 13 (N - (k + 1)) : ℤ) := by
    have h := hgrowthI
    rw [hfloor_m0] at h
    exact h
  have hfloor_rewrite :
      certifiedFloor (safeCap N) (N - (k + 1)) =
        certifiedFloor 13 (N - (k + 1)) := by rw [hCap13]
  have hif : (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) =
      (if k < 10 then (107 : ℤ) else 57) := by
    rw [hMd]
    split_ifs
    · exact hCutH
    · exact hCutL
  rw [hfloor_rewrite, hMass, hPay, hWidth, hDel, hA, hCutH, hCutL, hMd]
  rw [allowance_eq_cap, hCap13]
  -- Goal is now the `N = 67` inequality plus the nonnegative `N - 67` gap.
  have hLHS_le67 :
      7 * (1336 + 20 * ((N - 67 : ℕ) : ℤ) -
          4 * (certifiedFloor 13 (N - (k + 1)) : ℤ) -
          36 * ((k : ℤ) + 1) + 2 * allowanceCap 13 k g) ≤
        7 * (1336 - 4 * (strong13Table.getD (67 - (k + 1)) 0 : ℤ) -
          36 * ((k : ℤ) + 1) + 2 * allowanceCap 13 k g) := by
    nlinarith [hgrowthI']
  exact le_trans hLHS_le67 h67

set_option maxHeartbeats 4000000 in
/-- Parametric allowance inequality, parameterised over any certified
comparison-floor function.  The cap-13 branch uses the exact order-67 table;
the `C ≥ 14` branch uses the certified linear lower bound. -/
theorem allowance_bound {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : CertifiedFloor certifiedFloor)
    (N : ℕ) (hn : 67 ≤ N)
    (hC : 13 ≤ safeCap N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N -
        4 * (certifiedFloor (safeCap N) (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) := by
  by_cases hCap13 : safeCap N = 13
  · exact allowance_bound_cap13 hfloor N hn hCap13 k g hk lo hi
  · have hC14 : 14 ≤ safeCap N := by omega
    set C : ℕ := safeCap N with hCdef
    have hC13 : (13 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    have hC14I : (14 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC14
    have hC8 : 8 ≤ C := by omega
    have hbase : baseAllowance N = (C : ℤ) - 8 := by
      apply baseAllowance_eq
      omega
    have hmd : maxDeletionDepth N = C - 3 := rfl
    have hmdI : (maxDeletionDepth N : ℤ) = (C : ℤ) - 3 := by
      rw [hmd]
      rw [Nat.cast_sub (by omega : 3 ≤ C)]
      omega
    have hcle : C ≤ N - 1 := by
      simpa [C] using safeCap_le_sub_one N
    have hkC : k ≤ C - 3 := by simpa [hmd] using hk
    have hkN : k + 1 ≤ N := by omega
    have hm_cast : ((N - (k + 1) : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) - 1 := by
      have hsub : (N - (k + 1) : ℕ) + (k + 1) = N := Nat.sub_add_cancel hkN
      have hcast := congrArg (fun x : ℕ => (x : ℤ)) hsub
      push_cast at hcast
      linarith
    let a : ℕ := (C - 3) / 2
    have hC3 : 3 ≤ C := by omega
    have hdivmod := Nat.div_add_mod (C - 3) 2
    have hmodlt := Nat.mod_lt (C - 3) (by decide : 0 < 2)
    have hdivcast := congrArg (fun x : ℕ => (x : ℤ)) hdivmod
    have ha_le : 2 * (a : ℤ) ≤ (C : ℤ) - 3 := by
      dsimp [a]
      push_cast at hdivcast
      rw [Nat.cast_sub hC3] at hdivcast
      omega
    have ha_ge : (5 : ℤ) ≤ (a : ℤ) := by
      have hrem : (((C - 3) % 2 : ℕ) : ℤ) ≤ 1 := by
        have hle : (C - 3) % 2 ≤ 1 := by omega
        exact_mod_cast hle
      dsimp [a]
      push_cast at hdivcast
      rw [Nat.cast_sub hC3] at hdivcast
      omega
    have hmassCoeff : massCoefficient N = a := by
      unfold massCoefficient
      have hCs : safeCap N = C := hCdef.symm
      rw [hCs]
    have hfloor_LB := hfloor.general_lower C (N - (k + 1)) hC14
    have hfloor_LBI :
        (((a * ((N - (k + 1)) + (C - 3)) : ℕ)) : ℤ) ≤
          (certifiedFloor C (N - (k + 1)) : ℤ) := by
      exact_mod_cast hfloor_LB
    have hold_cast :
        (((a * ((N - (k + 1)) + (C - 3)) : ℕ)) : ℤ) =
          (a : ℤ) * ((N : ℤ) - (k : ℤ) - 1 + ((C : ℤ) - 3)) := by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hC3, hm_cast]
      norm_num
    have hls : (liveSupportReserve N : ℤ) = 2 * (C : ℤ) + 17 := by
      unfold liveSupportReserve
      push_cast
      ring
    have hmax : maxDebt N = ((C : ℤ) - 8) * (2 * (C : ℤ) + 17) := by
      unfold maxDebt
      rw [hbase, hls]
    have hdom : g ≤ maxDebt N + (C : ℤ) * ((maxDeletionDepth N - k : ℕ) : ℤ) := by
      have hnonneg : (0 : ℤ) ≤ ((maxDeletionDepth N - k : ℕ) : ℤ) := by positivity
      have hCnonneg : (0 : ℤ) ≤ (C : ℤ) := by positivity
      nlinarith
    have hallow : allowance N k g ≤
        baseAllowance N + 2 * (C : ℤ) * (k : ℤ) + g / 2 := by
      have h := allowance_upper N (by simpa [C] using hC) k hk g lo hdom
      simpa [C] using h
    have hgdiv : 14 * (g / 2) ≤ 7 * g := by
      have hmul := Int.ediv_mul_le g (by decide : (2 : ℤ) ≠ 0)
      nlinarith [hmul]
    have hpay : payPerDeletion N = 4 * (C : ℤ) - 16 := by
      unfold payPerDeletion deletionDepthBase
      ring
    have hwidth : widthScale N = 16 := by
      unfold widthScale witnessDegreeFloor
      norm_num
    have hdeletion : deletionDepthBase N = 2 * (C : ℤ) - 8 := rfl
    have hactive : (activeBase N : ℤ) = 2 * (C : ℤ) + 1 := by
      unfold activeBase
      push_cast
      ring
    have hcutH : cutoffHigh N = 8 * (C : ℤ) + 3 := by
      unfold cutoffHigh
      rw [hactive]
      ring
    have hcutL : cutoffLow N = 4 * (C : ℤ) + 5 := by
      unfold cutoffLow
      rw [hactive]
      ring
    have hmass : massConstant N = 4 * ((a : ℤ) * (N : ℤ) - 1) := by
      unfold massConstant
      rw [hmassCoeff]
    let R : ℤ :=
      14 * (-2 * (C : ℤ) * (a : ℤ) - 2 * (C : ℤ) * (k : ℤ) - 2 * (C : ℤ) +
        2 * (a : ℤ) * (k : ℤ) + 8 * (a : ℤ) + allowance N k g +
        8 * (k : ℤ) + 6)
    have hcancel :
        7 * (massConstant N -
            4 * (((a * ((N - (k + 1)) + (C - 3)) : ℕ)) : ℤ) -
          payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) = R := by
      rw [hmass, hold_cast, hpay]
      simp [R]
      ring
    have hLHS_le_R :
        7 * (massConstant N -
            4 * (certifiedFloor C (N - (k + 1)) : ℤ) -
          payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤ R := by
      calc 7 * (massConstant N -
            4 * (certifiedFloor C (N - (k + 1)) : ℤ) -
          payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g)
          ≤ 7 * (massConstant N -
            4 * (((a * ((N - (k + 1)) + (C - 3)) : ℕ)) : ℤ) -
          payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) := by
            nlinarith [hfloor_LBI]
        _ = R := hcancel
    have hRmid :
        R ≤ -28 * (C : ℤ) * (a : ℤ) - 14 * (C : ℤ) +
          28 * (a : ℤ) * (k : ℤ) + 112 * (a : ℤ) + 7 * g +
          112 * (k : ℤ) - 28 := by
      have htmp := hLHS_le_R
      have hRdef : R =
          14 * (-2 * (C : ℤ) * (a : ℤ) - 2 * (C : ℤ) * (k : ℤ) -
            2 * (C : ℤ) + 2 * (a : ℤ) * (k : ℤ) + 8 * (a : ℤ) +
            allowance N k g + 8 * (k : ℤ) + 6) := rfl
      have hbase_sub : baseAllowance N = (C : ℤ) - 8 := hbase
      nlinarith [hRdef, hallow, hgdiv, hbase_sub]
    have hR_le :
        R ≤
          3 * ((activeBase N : ℤ) + (k : ℤ)) +
            widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
            7 * g -
            (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) := by
      by_cases hkhigh : k < maxDeletionDepth N
      · rw [if_pos hkhigh]
        rw [hactive, hwidth, hdeletion, hcutH]
        have hkNat : k ≤ C - 4 := by
          rw [hmd] at hkhigh
          omega
        have hkI : (k : ℤ) ≤ (C : ℤ) - 4 := by
          have hcast : (k : ℤ) ≤ ((C - 4 : ℕ) : ℤ) := by exact_mod_cast hkNat
          rw [Nat.cast_sub (by omega : 4 ≤ C)] at hcast
          norm_num at hcast ⊢
          exact hcast
        have hfac_nonneg : (0 : ℤ) ≤ 28 * (a : ℤ) - 19 := by omega
        have hfac_nonpos : (k : ℤ) - (C : ℤ) + 4 ≤ 0 := by omega
        have hprod : (28 * (a : ℤ) - 19) * ((k : ℤ) - (C : ℤ) + 4) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hfac_nonneg hfac_nonpos
        have hRHS_eq :
            3 * ((2 * (C : ℤ) + 1) + (k : ℤ)) +
                16 * ((2 * (C : ℤ) - 8) + 8 * (k : ℤ)) + 7 * g -
                  (8 * (C : ℤ) + 3) =
            (3 * ((2 * (C : ℤ) + 1) + (k : ℤ)) +
                16 * ((2 * (C : ℤ) - 8) + 8 * (k : ℤ)) -
                  (8 * (C : ℤ) + 3)) + 7 * g := by ring
        rw [hRHS_eq]
        have hRHS_fixed :
            3 * ((2 * (C : ℤ) + 1) + (k : ℤ)) +
                16 * ((2 * (C : ℤ) - 8) + 8 * (k : ℤ)) -
                  (8 * (C : ℤ) + 3) =
            30 * (C : ℤ) + 131 * (k : ℤ) - 128 := by ring
        rw [hRHS_fixed]
        have hdiff :
            (-28 * (C : ℤ) * (a : ℤ) - 14 * (C : ℤ) +
                28 * (a : ℤ) * (k : ℤ) + 112 * (a : ℤ) + 7 * g +
                112 * (k : ℤ) - 28) -
              (30 * (C : ℤ) + 131 * (k : ℤ) - 128 + 7 * g) =
            (28 * (a : ℤ) - 19) * ((k : ℤ) - (C : ℤ) + 4) + (176 - 63 * (C : ℤ)) := by
          ring
        linarith [hRmid, hprod, hC14I, hdiff]
      · rw [if_neg hkhigh]
        rw [hactive, hwidth, hdeletion, hcutL]
        have hk_eq : k = maxDeletionDepth N := by
          rw [hmd] at hkhigh hk
          omega
        have hkI : (k : ℤ) = (C : ℤ) - 3 := by
          rw [hk_eq]
          exact hmdI
        have hRHS_eq :
            3 * ((2 * (C : ℤ) + 1) + (k : ℤ)) +
                16 * ((2 * (C : ℤ) - 8) + 8 * (k : ℤ)) + 7 * g -
                  (4 * (C : ℤ) + 5) =
            (34 * (C : ℤ) + 131 * (k : ℤ) - 130) + 7 * g := by ring
        rw [hRHS_eq]
        have hdiff2 :
            (-28 * (C : ℤ) * (a : ℤ) - 14 * (C : ℤ) +
                28 * (a : ℤ) * (k : ℤ) + 112 * (a : ℤ) + 7 * g +
                112 * (k : ℤ) - 28) -
              (34 * (C : ℤ) + 131 * (k : ℤ) - 130 + 7 * g) =
            -67 * (C : ℤ) + 28 * (a : ℤ) + 159 := by
          rw [hkI]
          ring
        have ha_upper : 28 * (a : ℤ) ≤ 14 * ((C : ℤ) - 3) := by nlinarith [ha_le]
        linarith [hRmid, hC13, ha_upper, hdiff2]
    exact le_trans hLHS_le_R hR_le

/-- The derived constants specialize to the order-67 values under
`H 67 = 14`. -/
theorem allowance_constants_at_67 (hH : Erdos151.H 67 = 14) :
    activeBase 67 = 27 ∧ denominatorOffset 67 = 28 ∧ slackIncrement 67 = 13 ∧
      baseAllowance 67 = 5 ∧ maxDeletionDepth 67 = 10 ∧ maxDebt 67 = 215 ∧
      massConstant 67 = 1336 ∧ payPerDeletion 67 = 36 ∧ widthScale 67 = 16 ∧
      cutoffHigh 67 = 107 ∧ cutoffLow 67 = 57 ∧ deletionDepthBase 67 = 18 := by
  have hC := safeCap_at_67 hH
  simp [activeBase, denominatorOffset, slackIncrement, baseAllowance,
    baseAllowanceNat, maxDeletionDepth, maxDebt, liveSupportReserve,
    massCoefficient, massConstant, payPerDeletion, deletionDepthBase,
    widthScale, witnessDegreeFloor, cutoffHigh, cutoffLow, hC]

/-- Order-67 cap value when `H N = 14`. -/
theorem safeCap_eq_of_H (N : ℕ) (hH : Erdos151.H N = 14) :
    safeCap N = 13 := by
  unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
  omega

/-- Sanity check for `N = 67`: the generalized inequality has the same shape as
the original `Allowance.allowance_bound` inequality under `H 67 = 14`. -/
theorem allowance_bound_reduces {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : CertifiedFloor certifiedFloor)
    (hH : Erdos151.H 67 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ 10) (lo : 0 ≤ g) (hi : g ≤ 215) :
    (7 * (massConstant 67 - 4 * (certifiedFloor 13 (67 - (k + 1)) : ℤ)
        - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (activeBase 67 + (k : ℤ)) +
        widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
        7 * g -
        (if k < maxDeletionDepth 67 then cutoffHigh 67 else cutoffLow 67)) ↔
    (7 * (1336 - 4 * (strong13Table.getD (67 - (k + 1)) 0 : ℤ)
        - 36 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (27 + (k : ℤ)) + 16 * (18 + 8 * (k : ℤ)) + 7 * g -
        (if k ≤ 9 then 107 else 57)) := by
  have hm : 67 - (k + 1) ≤ 67 := by omega
  have heq : certifiedFloor 13 (67 - (k + 1)) =
      strong13Table.getD (67 - (k + 1)) 0 := hfloor.thirteen_eq _ hm
  rw [heq]
  have hconst := allowance_constants_at_67 hH
  rcases hconst with ⟨hA, hD, hS, hB, hM, hDebt, hMass, hPay, hW, hCH, hCL, hDB⟩
  have hif10 : (if k < 10 then (107 : ℤ) else 57) =
      (if k ≤ 9 then (107 : ℤ) else 57) := by
    split_ifs with h1 h2 <;> omega
  rw [hA, hM, hMass, hPay, hW, hDB, hCH, hCL, hif10]
  rfl

/-- Restricted cap-13 specialization for `N = 67` under `H 67 = 14`. -/
theorem allowance_bound_at_67 (hH : Erdos151.H 67 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 67)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 67) :
    7 * (massConstant 67 -
        4 * (strong13Floor 13 (67 - (k + 1)) : ℤ)
      - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
    3 * (activeBase 67 + (k : ℤ)) +
      widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 67 then cutoffHigh 67 else cutoffLow 67) := by
  have hCeq := safeCap_eq_of_H 67 hH
  have hC : 13 ≤ safeCap 67 := by omega
  have hres := allowance_bound strong13Floor_certified 67 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 68` under `H 68 = 14`. -/
theorem allowance_bound_at_68 (hH : Erdos151.H 68 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 68)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 68) :
    7 * (massConstant 68 -
        4 * (strong13Floor 13 (68 - (k + 1)) : ℤ)
      - payPerDeletion 68 * ((k : ℤ) + 1) + 2 * allowance 68 k g) ≤
    3 * (activeBase 68 + (k : ℤ)) +
      widthScale 68 * (deletionDepthBase 68 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 68 then cutoffHigh 68 else cutoffLow 68) := by
  have hCeq := safeCap_eq_of_H 68 hH
  have hC : 13 ≤ safeCap 68 := by omega
  have hres := allowance_bound strong13Floor_certified 68 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 69` under `H 69 = 14`. -/
theorem allowance_bound_at_69 (hH : Erdos151.H 69 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 69)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 69) :
    7 * (massConstant 69 -
        4 * (strong13Floor 13 (69 - (k + 1)) : ℤ)
      - payPerDeletion 69 * ((k : ℤ) + 1) + 2 * allowance 69 k g) ≤
    3 * (activeBase 69 + (k : ℤ)) +
      widthScale 69 * (deletionDepthBase 69 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 69 then cutoffHigh 69 else cutoffLow 69) := by
  have hCeq := safeCap_eq_of_H 69 hH
  have hC : 13 ≤ safeCap 69 := by omega
  have hres := allowance_bound strong13Floor_certified 69 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 70` under `H 70 = 14`. -/
theorem allowance_bound_at_70 (hH : Erdos151.H 70 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 70)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 70) :
    7 * (massConstant 70 -
        4 * (strong13Floor 13 (70 - (k + 1)) : ℤ)
      - payPerDeletion 70 * ((k : ℤ) + 1) + 2 * allowance 70 k g) ≤
    3 * (activeBase 70 + (k : ℤ)) +
      widthScale 70 * (deletionDepthBase 70 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 70 then cutoffHigh 70 else cutoffLow 70) := by
  have hCeq := safeCap_eq_of_H 70 hH
  have hC : 13 ≤ safeCap 70 := by omega
  have hres := allowance_bound strong13Floor_certified 70 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 71` under `H 71 = 14`. -/
theorem allowance_bound_at_71 (hH : Erdos151.H 71 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 71)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 71) :
    7 * (massConstant 71 -
        4 * (strong13Floor 13 (71 - (k + 1)) : ℤ)
      - payPerDeletion 71 * ((k : ℤ) + 1) + 2 * allowance 71 k g) ≤
    3 * (activeBase 71 + (k : ℤ)) +
      widthScale 71 * (deletionDepthBase 71 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 71 then cutoffHigh 71 else cutoffLow 71) := by
  have hCeq := safeCap_eq_of_H 71 hH
  have hC : 13 ≤ safeCap 71 := by omega
  have hres := allowance_bound strong13Floor_certified 71 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 72` under `H 72 = 14`. -/
theorem allowance_bound_at_72 (hH : Erdos151.H 72 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 72)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 72) :
    7 * (massConstant 72 -
        4 * (strong13Floor 13 (72 - (k + 1)) : ℤ)
      - payPerDeletion 72 * ((k : ℤ) + 1) + 2 * allowance 72 k g) ≤
    3 * (activeBase 72 + (k : ℤ)) +
      widthScale 72 * (deletionDepthBase 72 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 72 then cutoffHigh 72 else cutoffLow 72) := by
  have hCeq := safeCap_eq_of_H 72 hH
  have hC : 13 ≤ safeCap 72 := by omega
  have hres := allowance_bound strong13Floor_certified 72 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 73` under `H 73 = 14`. -/
theorem allowance_bound_at_73 (hH : Erdos151.H 73 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 73)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 73) :
    7 * (massConstant 73 -
        4 * (strong13Floor 13 (73 - (k + 1)) : ℤ)
      - payPerDeletion 73 * ((k : ℤ) + 1) + 2 * allowance 73 k g) ≤
    3 * (activeBase 73 + (k : ℤ)) +
      widthScale 73 * (deletionDepthBase 73 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 73 then cutoffHigh 73 else cutoffLow 73) := by
  have hCeq := safeCap_eq_of_H 73 hH
  have hC : 13 ≤ safeCap 73 := by omega
  have hres := allowance_bound strong13Floor_certified 73 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 74` under `H 74 = 14`. -/
theorem allowance_bound_at_74 (hH : Erdos151.H 74 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 74)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 74) :
    7 * (massConstant 74 -
        4 * (strong13Floor 13 (74 - (k + 1)) : ℤ)
      - payPerDeletion 74 * ((k : ℤ) + 1) + 2 * allowance 74 k g) ≤
    3 * (activeBase 74 + (k : ℤ)) +
      widthScale 74 * (deletionDepthBase 74 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 74 then cutoffHigh 74 else cutoffLow 74) := by
  have hCeq := safeCap_eq_of_H 74 hH
  have hC : 13 ≤ safeCap 74 := by omega
  have hres := allowance_bound strong13Floor_certified 74 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Cap-13 specialization for `N = 75` under `H 75 = 14`. -/
theorem allowance_bound_at_75 (hH : Erdos151.H 75 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 75)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 75) :
    7 * (massConstant 75 -
        4 * (strong13Floor 13 (75 - (k + 1)) : ℤ)
      - payPerDeletion 75 * ((k : ℤ) + 1) + 2 * allowance 75 k g) ≤
    3 * (activeBase 75 + (k : ℤ)) +
      widthScale 75 * (deletionDepthBase 75 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 75 then cutoffHigh 75 else cutoffLow 75) := by
  have hCeq := safeCap_eq_of_H 75 hH
  have hC : 13 ≤ safeCap 75 := by omega
  have hres := allowance_bound strong13Floor_certified 75 (by omega) hC k g hk lo hi
  simpa [hCeq] using hres

/-- Analytic specialization for `N ≥ 76`, a corollary of the uniform
parametric theorem (for any certified comparison floor). -/
theorem allowance_bound_ge_76 {certifiedFloor : ℕ → ℕ → ℕ}
    (hfloor : CertifiedFloor certifiedFloor)
    (N : ℕ) (hN : 76 ≤ N)
    (hC : 13 ≤ safeCap N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N -
        4 * (certifiedFloor (safeCap N) (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) :=
  allowance_bound hfloor N (by omega) hC k g hk lo hi

end Erdos151.GeneralAllowance

