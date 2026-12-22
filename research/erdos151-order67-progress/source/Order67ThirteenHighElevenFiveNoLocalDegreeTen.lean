import Order67ThirteenHighElevenFiveNoDegreeEleven

/-! Local ten-set exclusion for the five-isolate branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
/-- In the exactly-five isolated-hub branch, a bare ten-neighborhood with at
least five low spokes cannot be ordinary-local. Its floor and the five isolate
shortages exceed the marked budget. -/
theorem rank_eleven_five_eights_bare_ten_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hSpokes : 5 ≤ spokes G H p)
    (hLocal : OrdinaryLocal G (ManyHigh.bareRow G p)) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  let S := B ∩ H
  let Y := (H \ B).erase p
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hB10 : B.card = 10 := (TwelveHighUpper.bare_row_card p).trans hp10
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hp8 : spokes G H p ≠ 8 := by
    intro hp8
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
  have hUsubset : U ⊆ Y := by
    intro q hqU
    have hqH := (mem_filter.mp hqU).1
    have hq8 := (mem_filter.mp hqU).2
    have hqNe : q ≠ p := by
      intro hEq
      subst q
      exact hp8 hq8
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
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    have hqH := (mem_filter.mp hq).1
    have hq8 := (mem_filter.mp hq).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      hqH hq8 hxH (mem_filter.mp hx).2.1).elim
  have hShort : 5 ≤ (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) := by
    have hTermEq (y : Fin 67) (hy : y ∈ U) :
        2 - bareContacts G S y - (if y ∈ U then 1 else 0) = 1 := by
      rw [hContactZero y hy]
      simp [hy]
    have hSumU : (∑ y ∈ U, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) = U.card := by
      calc
        _ = ∑ y ∈ U, (1 : Nat) := by
          apply sum_congr rfl
          intro y hy
          exact hTermEq y hy
        _ = U.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hUsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumU, hMany] at hSum
    exact hSum
  have hShort' : 5 ≤ (∑ y ∈ (H \ B).erase p,
      (2 - bareContacts G (B ∩ H) y - (if y ∈ U then 1 else 0))) := by
    simpa [S, Y] using hShort
  have hShortAligned : 5 ≤ (∑ y ∈ Y,
      (2 - bareContacts G (B ∩ H) y - (if y ∈ U then 1 else 0))) := by
    simpa [S] using hShort
  have hLowSpokes : bareContacts G (B \ H) p = spokes G H p := by
    have hEq : bareContacts G (B \ H) p = spokes G H p := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, ManyHigh.bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    exact hEq
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hB hpH hpNotB hFloor
  have hBudget' : 63 + U.card + bareContacts G (B \ H) p +
      (∑ x ∈ B ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H B p +
      (∑ y ∈ Y, (2 - bareContacts G (B ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * B.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (B ∩ U).card := by
    simpa [U, Y] using hBudget
  have hRightZero : (B ∩ U).card = 0 := by rw [hBU, card_empty]
  have hContr : False := by
    rw [hRightZero] at hBudget'
    rw [hMany] at hBudget'
    simp only [if_neg hp8, mul_zero, add_zero] at hBudget'
    have hRoot : 5 ≤ bareContacts G (B \ H) p := hLowSpokes ▸ hSpokes
    have hDelta : 0 ≤ ∑ x ∈ B ∩ H, (7 - spokes G H x) := by positivity
    have hRem : 0 ≤ bareRemainingExcess G H B p := Nat.zero_le _
    omega
  exact hContr

#print axioms rank_eleven_five_eights_bare_ten_not_local

end Erdos151.Order67
