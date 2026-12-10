import Order67ThirteenHighElevenFiveIsolatesGrade

/-! First rank-eleven exclusion in the isolated five-hub branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut markedShortage)

open Classical in
/-- With exactly five eight-spoke highs, no high has bare degree eleven.
Its bare neighborhood omits all five isolated hubs, which charge ten units
in the shortage-refined marked budget. -/
theorem rank_eleven_five_eights_no_bare_degree_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) : bareDegree G p ≠ 11 := by
  intro hp11
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB11 : B.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hpU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    have hExact := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hpH hp8
    omega
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hqU := (mem_inter.mp hq).2
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hqB := (mem_inter.mp hq).1
    have hpqBare := (mem_filter.mp hqB).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hpH hpqBare.1.symm).elim
  have hNoChosenU : B ∩ U = ∅ := hBU
  have hLocal := ordinary_local_of_maximum_independent hB (hB11.trans hAlpha.symm)
  have hFloor : 74 ≤ effective G B :=
    effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hB hpH hpNotB hFloor
  let S := B ∩ H
  let Y := (H \ B).erase p
  have hUsubset : U ⊆ Y := by
    intro q hqU
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hqNe : q ≠ p := by
      intro hEq
      subst q
      exact hpU hqU
    have hqNotB : q ∉ B := by
      intro hqB
      have hqpBare := (mem_filter.mp hqB).2
      exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
        hqH hq8 hpH hqpBare.1.symm).elim
    exact mem_erase.mpr ⟨hqNe, mem_sdiff.mpr ⟨hqH, hqNotB⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ U) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxS := (mem_filter.mp hx).1
    have hxH := (mem_inter.mp hxS).2
    have hqH := (mem_filter.mp hq).1
    have hq8 := (mem_filter.mp hq).2
    have hxBare := (mem_filter.mp hx).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hxH hxBare.1).elim
  have hShort : 5 ≤ (∑ q ∈ Y, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) := by
    have hTermEq (q : Fin 67) (hq : q ∈ U) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      rw [hContactZero q hq]
      simp [hq]
    have hSumU : (∑ q ∈ U, (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = U.card := by
      calc
        _ = ∑ q ∈ U, (1 : Nat) := by
          apply sum_congr rfl
          intro q hq
          exact hTermEq q hq
        _ = U.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hUsubset
      (f := fun q => 2 - bareContacts G S q - (if q ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumU, hMany] at hSum
    exact hSum
  have hShort' : 5 ≤ (∑ y ∈ Y,
      (2 - bareContacts G (B ∩ H) y - (if y ∈ U then 1 else 0))) := by
    simpa [S] using hShort
  have hBudget' : 74 + U.card + bareContacts G (B \ H) p +
      (∑ x ∈ B ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H B p +
      (∑ y ∈ Y, (2 - bareContacts G (B ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * B.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (B ∩ U).card := by
    simpa [U, Y] using hBudget
  have hU5 : U.card = 5 := hMany
  have hRightZero : (B ∩ U).card = 0 := by rw [hNoChosenU, card_empty]
  have hpSp : spokes G H p ≠ 8 := by
    intro hp8
    exact hpU (mem_filter.mpr ⟨hpH, hp8⟩)
  have hContr : False := by
    rw [hU5, hRightZero] at hBudget'
    simp only [if_neg hpSp, mul_zero, add_zero] at hBudget'
    have hRootContacts : 0 ≤ bareContacts G (B \ H) p := Nat.zero_le _
    have hDef : 0 ≤ ∑ x ∈ B ∩ H, (7 - spokes G H x) := by positivity
    have hRem : 0 ≤ bareRemainingExcess G H B p := Nat.zero_le _
    omega
  exact hContr

#print axioms rank_eleven_five_eights_no_bare_degree_eleven

end Erdos151.Order67
