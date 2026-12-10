import Order67ThirteenHighElevenFiveIsolateFormerAnchorsImpossible

/-! An exact (10,4) anchor's bare ten cannot itself be ordinary-local. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)
open Classical

/-- With five isolated eight-spoke highs, the bare ten of a (10,4) high is
not ordinary-local: the floor, four centered contacts, and five isolate
shortages already exceed the marked allowance. -/
theorem rank_eleven_five_eights_bare_ten_four_spokes_not_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p = 4)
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
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    omega
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp (mem_inter.mp hq).2).1 (mem_filter.mp (mem_inter.mp hq).2).2
      hpH ((mem_filter.mp (mem_inter.mp hq).1).2.1.symm)).elim
  have hUsubset : U ⊆ Y := by
    intro q hq
    have hqH := (mem_filter.mp hq).1
    have hqNotB : q ∉ B := by
      intro hqB
      exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
        hqH (mem_filter.mp hq).2 hpH ((mem_filter.mp hqB).2.1.symm)).elim
    exact mem_erase.mpr ⟨by
      intro heq
      subst q
      exact hpNotU hq,
      mem_sdiff.mpr ⟨hqH, hqNotB⟩⟩
  have hContactZero (q : Fin 67) (hq : q ∈ U) : bareContacts G S q = 0 := by
    change (S.filter (Bare G q)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp hq).1 (mem_filter.mp hq).2 hxH (mem_filter.mp hx).2.1).elim
  have hShort : 5 ≤ (∑ y ∈ Y,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) := by
    have hTerm (q : Fin 67) (hq : q ∈ U) :
        2 - bareContacts G S q - (if q ∈ U then 1 else 0) = 1 := by
      rw [hContactZero q hq]
      simp [hq]
    have hSumU : (∑ q ∈ U,
        (2 - bareContacts G S q - (if q ∈ U then 1 else 0))) = U.card := by
      calc
        _ = ∑ q ∈ U, (1 : Nat) := by
          apply sum_congr rfl
          intro q hq
          exact hTerm q hq
        _ = U.card := by simp
    have hSum := sum_le_sum_of_subset_of_nonneg hUsubset
      (f := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ _ => Nat.zero_le _)
    rw [hSumU, hMany] at hSum
    exact hSum
  have hLowSpokes : bareContacts G (B \ H) p = spokes G H p := by
    unfold bareContacts spokes ElevenHighThirteen.lows
    congr 1
    ext x
    simp only [B, ManyHigh.bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
    tauto
  have hBudget := rank_eleven_marked_budget_with_shortages c hH hAlpha hB hpH hpNotB hFloor
  have hBudget' : 63 + U.card + bareContacts G (B \ H) p +
      (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H B p +
      (∑ y ∈ Y, (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) ) ≤
      5 * B.card + 26 + (if spokes G H p = 8 then 1 else 0) + 2 * (B ∩ U).card := by
    simpa [U, Y] using hBudget
  have hRightZero : (B ∩ U).card = 0 := by rw [hBU, card_empty]
  rw [hRightZero, hMany] at hBudget'
  simp only [if_neg (by omega : spokes G H p ≠ 8), mul_zero, add_zero] at hBudget'
  have hRoot : bareContacts G (B \ H) p = 4 := hLowSpokes.trans hp4
  have hDelta : 0 ≤ (∑ x ∈ S, (7 - spokes G H x)) := by positivity
  have hRem : 0 ≤ bareRemainingExcess G H B p := Nat.zero_le _
  omega

#print axioms rank_eleven_five_eights_bare_ten_four_spokes_not_local

end Erdos151.Order67
