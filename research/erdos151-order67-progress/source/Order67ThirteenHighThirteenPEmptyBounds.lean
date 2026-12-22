import Order67ThirteenHighThirteenPIndep

/-!
# Bounds in the `P = empty` branch at independence thirteen

When `P = eightTenHighs G H` is empty, every high has `b + c <= 17` because the
`(11,7)` type is already empty.  In particular an eight-spoke high has bare
degree at most nine.  The profile and bare-sum floor then show that every maximum
thirteen-set has at least seven highs.

The lower bounds in this file are the first quantitative ingredients of the
manuscript's no-`P` analysis.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- With `P` empty, every high satisfies `b + c <= 17`. -/
theorem noP_grade_add_spokes_le_seventeen
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) :
    bareDegree G v + spokes G H v ≤ 17 := by
  have hQ := seven_eleven_empty hG hNo14 hH hLow hSpokes hAlpha
  have hvP : v ∉ eightTenHighs G H := by rw [hP]; simp
  exact nonP_high_sum_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hQ hvH hvP

#print axioms noP_grade_add_spokes_le_seventeen

open Classical in
/-- With `P` empty, an eight-spoke high has bare degree at most nine. -/
theorem noP_eight_spoke_grade_le_nine
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) (hv8 : spokes G H v = 8) :
    bareDegree G v ≤ 9 := by
  have := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hvH
  omega

#print axioms noP_eight_spoke_grade_le_nine

open Classical in
/-- With `P` empty, an eight-spoke high has at most one high bare contact. -/
theorem noP_eight_spoke_high_contacts_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) (hv8 : spokes G H v = 8) :
    bareContacts G H v ≤ 1 := by
  have hb := noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hvH hv8
  have hCut := (bare_row_cut (G := G) (H := H) v).1
  have hCut2 := (bare_row_cut (G := G) (H := H) v).2
  change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at hCut
  change (bareRow G v ∩ H).card = bareContacts G H v at hCut2
  omega

#print axioms noP_eight_spoke_high_contacts_le_one

open Classical in
/-- Every maximum thirteen-set has at least seven highs when `P` is empty. -/
theorem noP_width_ge_seven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    7 ≤ (I ∩ H).card := by
  classical
  let t := (I ∩ H).card
  have hFloor : 95 ≤ ∑ y ∈ I, bareDegree G y :=
    thirteen_thirteen_bare_sum_ge hG hNo14 hI hI13
  have hSplit := Finset.sum_sdiff (f := fun y => bareDegree G y)
    (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 := fun v hv => hLow v (mem_sdiff.mp hv).2
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at hsum
    exact hsum
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) ≤ 9 * t + spokeDeficit G H I := by
    have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 9 + (8 - spokes G H v) := by
      have henv := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_inter.mp hv).2
      omega
    have hsum := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    change _ ≤ t * 9 + spokeDeficit G H I at hsum
    rw [Nat.mul_comm t 9] at hsum
    exact hsum
  have hDeficit : spokeDeficit G H I ≤ t - 4 := by
    have h := thirteen_thirteen_spoke_deficit_le hG hNo14 hH hAlpha hLow hSpokes hI hI13
    change spokeDeficit G H I ≤ (I ∩ H).card - 4 at h
    exact h
  have hPart := card_sdiff_add_card_inter I H
  have hWidthLe : t ≤ 13 := by
    change (I ∩ H).card ≤ 13
    calc (I ∩ H).card ≤ H.card := card_le_card inter_subset_right
      _ = 13 := hH
  -- The two sums add to at most `65 + 5t`.
  have hTotal : (∑ y ∈ I, bareDegree G y) ≤ 65 + 5 * t := by
    have hL : (I \ H).card = 13 - t := by
      change (I \ H).card = 13 - (I ∩ H).card
      omega
    have hlow' : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (13 - t) := by
      rw [hL] at hLowSum
      exact hLowSum
    rw [← hSplit]
    omega
  omega

#print axioms noP_width_ge_seven

end Erdos151.Order67.ThirteenHighThirteen
