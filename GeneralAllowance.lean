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
* `maxDeletionDepth N = C - 3` is the live-deletion depth bound
  (10 at order 67);
* `liveSupportReserve N = 2 * C + 17` is the cap-derived support budget
  (43 at order 67), and `maxDebt N = (C - 8) * liveSupportReserve N`
  (215 at order 67);
* `deletionDepthBase N = 2 * C - 8` is the cap width coefficient
  (18 at order 67) and `payPerDeletion N = 2 * deletionDepthBase N`
  (36 at order 67);
* `widthScale N = 2 * 8 = 16` is twice the witness minimum degree;
* `cutoffHigh N = 4 * activeBase N - 1` and
  `cutoffLow N = 2 * activeBase N + 3` (107 and 57 at order 67);
* `comparisonFloor N m = (C - 8) * (m + maxDeletionDepth N)` along the
  remaining-order walk (zero beyond the host order) replaces the former
  fixed cap-13 lookup table.

The recurrence upper bound and the parametric inequality `allowance_bound`
are proved analytically for every `N` with `13 ≤ C`, without a finite
order-67 table or fixed ten-step cutoff.  The `N = 67, …, 75` corollaries
record the exact cap-13 specializations under `H N = 14`.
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

/-- Derived mass constant `4 * ((C - 8) * N - 1)`; at `C = 13, N = 67`
this is `1336`. -/
noncomputable def massConstant (N : ℕ) : ℤ :=
  4 * (baseAllowance N * (N : ℤ) - 1)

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

/-- Cap-and-walk comparison floor for remaining order `m`: the per-vertex
base allowance `C - 8` times the remaining order plus the live-deletion
reserve `maxDeletionDepth N`.  It is zero outside the host order. -/
noncomputable def comparisonFloor (N m : ℕ) : ℕ :=
  if m < N then baseAllowanceNat N * (m + maxDeletionDepth N) else 0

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

/-- Parametric allowance inequality, with all constants derived from the
safe-set cap `C` and the live-deletion walk. -/
theorem allowance_bound (N : ℕ) (hn : 67 ≤ N)
    (hC : 13 ≤ safeCap N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) := by
  set C : ℕ := safeCap N with hCdef
  have hC13 : (13 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
  have hC8 : 8 ≤ C := by omega
  have hbase : baseAllowance N = (C : ℤ) - 8 := by
    apply baseAllowance_eq
    omega
  have hbaseNat : (baseAllowanceNat N : ℤ) = (C : ℤ) - 8 := by
    unfold baseAllowanceNat
    rw [Nat.cast_sub hC8]
    norm_num
  have hmd : maxDeletionDepth N = C - 3 := rfl
  have hmdI : (maxDeletionDepth N : ℤ) = (C : ℤ) - 3 := by
    rw [hmd]
    rw [Nat.cast_sub (by omega : 3 ≤ C)]
    omega
  have hcle : C ≤ N - 1 := by
    simpa [C] using safeCap_le_sub_one N
  have hkC : k ≤ C - 3 := by simpa [hmd] using hk
  have hkN : k + 1 ≤ N := by omega
  have hmN : N - (k + 1) < N := by omega
  have hm_cast : ((N - (k + 1) : ℕ) : ℤ) = (N : ℤ) - (k : ℤ) - 1 := by
    have hsub : (N - (k + 1) : ℕ) + (k + 1) = N := Nat.sub_add_cancel hkN
    have hcast := congrArg (fun x : ℕ => (x : ℤ)) hsub
    push_cast at hcast
    linarith
  have hfloor_eq : comparisonFloor N (N - (k + 1)) =
      baseAllowanceNat N * ((N - (k + 1)) + maxDeletionDepth N) := by
    unfold comparisonFloor
    simp [hmN]
  have hfloor_cast : (comparisonFloor N (N - (k + 1)) : ℤ) =
      ((C : ℤ) - 8) * ((N : ℤ) - (k : ℤ) - 1 + ((C : ℤ) - 3)) := by
    rw [hfloor_eq]
    push_cast
    rw [hbaseNat, hm_cast, hmdI]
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
  have hmass : massConstant N = 4 * (((C : ℤ) - 8) * (N : ℤ) - 1) := by
    unfold massConstant
    rw [hbase]
  have hcancel :
      massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
        - payPerDeletion N * ((k : ℤ) + 1) =
      2 * allowance N k g -
        4 * ((C : ℤ) - 8) * (maxDeletionDepth N : ℤ) -
        16 * ((k : ℤ) + 1) - 4 -
        2 * allowance N k g := by
    rw [hmass, hfloor_cast, hpay, hmdI]
    ring
  have hkey :
      7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
        - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) =
      14 * allowance N k g -
        28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
        112 * ((k : ℤ) + 1) - 28 := by
    rw [hmass, hfloor_cast, hpay]
    ring
  rw [hkey]
  have hLbound :
      14 * allowance N k g -
        28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
        112 * ((k : ℤ) + 1) - 28 ≤
      14 * (baseAllowance N + 2 * (C : ℤ) * (k : ℤ) + g / 2) -
        28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
        112 * ((k : ℤ) + 1) - 28 := by
    linarith
  have hbase_sub : baseAllowance N = (C : ℤ) - 8 := hbase
  have hmid :
      14 * allowance N k g -
        28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
        112 * ((k : ℤ) + 1) - 28 ≤
      14 * ((C : ℤ) - 8) + 28 * (C : ℤ) * (k : ℤ) + 7 * g -
        28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
        112 * ((k : ℤ) + 1) - 28 := by
    have htmp := hLbound
    rw [hbase_sub] at htmp
    have hdist :
        14 * (((C : ℤ) - 8) + 2 * (C : ℤ) * (k : ℤ) + g / 2) -
            28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
            112 * ((k : ℤ) + 1) - 28 =
        14 * ((C : ℤ) - 8) + 28 * (C : ℤ) * (k : ℤ) + 14 * (g / 2) -
            28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
            112 * ((k : ℤ) + 1) - 28 := by ring
    linarith [htmp, hgdiv, hdist]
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
    have hfac_nonneg : (0 : ℤ) ≤ 28 * (C : ℤ) - 243 := by omega
    have hfac_nonpos : (k : ℤ) - (C : ℤ) + 4 ≤ 0 := by omega
    have hprod : (28 * (C : ℤ) - 243) * ((k : ℤ) - (C : ℤ) + 4) ≤ 0 :=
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
        (14 * ((C : ℤ) - 8) + 28 * (C : ℤ) * (k : ℤ) -
            28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
            112 * ((k : ℤ) + 1) - 28) -
          (30 * (C : ℤ) + 131 * (k : ℤ) - 128 + 7 * g) =
        (28 * (C : ℤ) - 243) * ((k : ℤ) - (C : ℤ) + 4) -
          63 * (C : ℤ) + 176 - 7 * g := by ring
    linarith [hmid, hprod, hC13, hdiff]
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
        (14 * ((C : ℤ) - 8) + 28 * (C : ℤ) * (k : ℤ) -
            28 * ((C : ℤ) - 8) * ((C : ℤ) - 3) -
            112 * ((k : ℤ) + 1) - 28) -
          (34 * (C : ℤ) + 131 * (k : ℤ) - 130 + 7 * g) =
        -39 * (C : ℤ) - 65 - 7 * g := by
      rw [hkI]
      ring
    linarith [hmid, hC13, hdiff2]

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
    massConstant, payPerDeletion, deletionDepthBase, widthScale,
    witnessDegreeFloor, cutoffHigh, cutoffLow, hC]

/-- Sanity check for `N = 67`: the generalized inequality has the same shape as
the original `Allowance.allowance_bound` inequality under `H 67 = 14`. -/
theorem allowance_bound_reduces (hH : Erdos151.H 67 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ 10) (lo : 0 ≤ g) (hi : g ≤ 215) :
    (7 * (massConstant 67 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
        - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (activeBase 67 + (k : ℤ)) +
        widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
        7 * g -
        (if k < maxDeletionDepth 67 then cutoffHigh 67 else cutoffLow 67)) ↔
    (7 * (1336 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
        - 36 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
      3 * (27 + (k : ℤ)) + 16 * (18 + 8 * (k : ℤ)) + 7 * g -
        (if k ≤ 9 then 107 else 57)) := by
  have hconst := allowance_constants_at_67 hH
  rcases hconst with ⟨hA, hD, hS, hB, hM, hDebt, hMass, hPay, hW, hCH, hCL, hDB⟩
  have hif : (if k < maxDeletionDepth 67 then cutoffHigh 67 else cutoffLow 67) =
      (if k ≤ 9 then (107 : ℤ) else 57) := by
    rw [hM]
    split_ifs with h1 h2
    · exact hCH
    · omega
    · omega
    · exact hCL
  have hif10 : (if k < 10 then (107 : ℤ) else 57) =
      (if k ≤ 9 then (107 : ℤ) else 57) := by
    split_ifs with h1 h2 <;> omega
  rw [hA, hM, hMass, hPay, hW, hDB, hCH, hCL, hif10]
  norm_num

/-- Restricted cap-13 specialization for `N = 67` under `H 67 = 14`. -/
theorem allowance_bound_at_67 (hH : Erdos151.H 67 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 67)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 67) :
    7 * (massConstant 67 - 4 * (comparisonFloor 67 (67 - (k + 1)) : ℤ)
      - payPerDeletion 67 * ((k : ℤ) + 1) + 2 * allowance 67 k g) ≤
    3 * (activeBase 67 + (k : ℤ)) +
      widthScale 67 * (deletionDepthBase 67 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 67 then cutoffHigh 67 else cutoffLow 67) := by
  have hC : 13 ≤ safeCap 67 := by
    have := safeCap_at_67 hH
    omega
  exact allowance_bound 67 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 68` under `H 68 = 14`. -/
theorem allowance_bound_at_68 (hH : Erdos151.H 68 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 68)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 68) :
    7 * (massConstant 68 - 4 * (comparisonFloor 68 (68 - (k + 1)) : ℤ)
      - payPerDeletion 68 * ((k : ℤ) + 1) + 2 * allowance 68 k g) ≤
    3 * (activeBase 68 + (k : ℤ)) +
      widthScale 68 * (deletionDepthBase 68 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 68 then cutoffHigh 68 else cutoffLow 68) := by
  have hC : 13 ≤ safeCap 68 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 68 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 69` under `H 69 = 14`. -/
theorem allowance_bound_at_69 (hH : Erdos151.H 69 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 69)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 69) :
    7 * (massConstant 69 - 4 * (comparisonFloor 69 (69 - (k + 1)) : ℤ)
      - payPerDeletion 69 * ((k : ℤ) + 1) + 2 * allowance 69 k g) ≤
    3 * (activeBase 69 + (k : ℤ)) +
      widthScale 69 * (deletionDepthBase 69 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 69 then cutoffHigh 69 else cutoffLow 69) := by
  have hC : 13 ≤ safeCap 69 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 69 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 70` under `H 70 = 14`. -/
theorem allowance_bound_at_70 (hH : Erdos151.H 70 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 70)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 70) :
    7 * (massConstant 70 - 4 * (comparisonFloor 70 (70 - (k + 1)) : ℤ)
      - payPerDeletion 70 * ((k : ℤ) + 1) + 2 * allowance 70 k g) ≤
    3 * (activeBase 70 + (k : ℤ)) +
      widthScale 70 * (deletionDepthBase 70 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 70 then cutoffHigh 70 else cutoffLow 70) := by
  have hC : 13 ≤ safeCap 70 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 70 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 71` under `H 71 = 14`. -/
theorem allowance_bound_at_71 (hH : Erdos151.H 71 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 71)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 71) :
    7 * (massConstant 71 - 4 * (comparisonFloor 71 (71 - (k + 1)) : ℤ)
      - payPerDeletion 71 * ((k : ℤ) + 1) + 2 * allowance 71 k g) ≤
    3 * (activeBase 71 + (k : ℤ)) +
      widthScale 71 * (deletionDepthBase 71 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 71 then cutoffHigh 71 else cutoffLow 71) := by
  have hC : 13 ≤ safeCap 71 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 71 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 72` under `H 72 = 14`. -/
theorem allowance_bound_at_72 (hH : Erdos151.H 72 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 72)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 72) :
    7 * (massConstant 72 - 4 * (comparisonFloor 72 (72 - (k + 1)) : ℤ)
      - payPerDeletion 72 * ((k : ℤ) + 1) + 2 * allowance 72 k g) ≤
    3 * (activeBase 72 + (k : ℤ)) +
      widthScale 72 * (deletionDepthBase 72 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 72 then cutoffHigh 72 else cutoffLow 72) := by
  have hC : 13 ≤ safeCap 72 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 72 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 73` under `H 73 = 14`. -/
theorem allowance_bound_at_73 (hH : Erdos151.H 73 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 73)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 73) :
    7 * (massConstant 73 - 4 * (comparisonFloor 73 (73 - (k + 1)) : ℤ)
      - payPerDeletion 73 * ((k : ℤ) + 1) + 2 * allowance 73 k g) ≤
    3 * (activeBase 73 + (k : ℤ)) +
      widthScale 73 * (deletionDepthBase 73 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 73 then cutoffHigh 73 else cutoffLow 73) := by
  have hC : 13 ≤ safeCap 73 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 73 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 74` under `H 74 = 14`. -/
theorem allowance_bound_at_74 (hH : Erdos151.H 74 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 74)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 74) :
    7 * (massConstant 74 - 4 * (comparisonFloor 74 (74 - (k + 1)) : ℤ)
      - payPerDeletion 74 * ((k : ℤ) + 1) + 2 * allowance 74 k g) ≤
    3 * (activeBase 74 + (k : ℤ)) +
      widthScale 74 * (deletionDepthBase 74 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 74 then cutoffHigh 74 else cutoffLow 74) := by
  have hC : 13 ≤ safeCap 74 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 74 (by omega) hC k g hk lo hi

/-- Cap-13 specialization for `N = 75` under `H 75 = 14`. -/
theorem allowance_bound_at_75 (hH : Erdos151.H 75 = 14)
    (k : ℕ) (g : ℤ) (hk : k ≤ maxDeletionDepth 75)
    (lo : 0 ≤ g) (hi : g ≤ maxDebt 75) :
    7 * (massConstant 75 - 4 * (comparisonFloor 75 (75 - (k + 1)) : ℤ)
      - payPerDeletion 75 * ((k : ℤ) + 1) + 2 * allowance 75 k g) ≤
    3 * (activeBase 75 + (k : ℤ)) +
      widthScale 75 * (deletionDepthBase 75 + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth 75 then cutoffHigh 75 else cutoffLow 75) := by
  have hC : 13 ≤ safeCap 75 := by
    unfold safeCap Erdos151.GeneralContactEstimates.safeSetCap
    omega
  exact allowance_bound 75 (by omega) hC k g hk lo hi

/-- Analytic specialization for `N ≥ 76`, now a corollary of the uniform
parametric theorem. -/
theorem allowance_bound_ge_76 (N : ℕ) (hN : 76 ≤ N)
    (hC : 13 ≤ safeCap N) (k : ℕ) (g : ℤ)
    (hk : k ≤ maxDeletionDepth N) (lo : 0 ≤ g) (hi : g ≤ maxDebt N) :
    7 * (massConstant N - 4 * (comparisonFloor N (N - (k + 1)) : ℤ)
      - payPerDeletion N * ((k : ℤ) + 1) + 2 * allowance N k g) ≤
    3 * ((activeBase N : ℤ) + (k : ℤ)) +
      widthScale N * (deletionDepthBase N + 8 * (k : ℤ)) +
      7 * g -
      (if k < maxDeletionDepth N then cutoffHigh N else cutoffLow N) :=
  allowance_bound N (by omega) hC k g hk lo hi

end Erdos151.GeneralAllowance
