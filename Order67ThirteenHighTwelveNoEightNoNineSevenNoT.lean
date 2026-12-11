import Order67ThirteenHighTwelveNoEightNoNineSevenBudget
import Order67ThirteenHighTwelveNoEightNineSixSuccessorDichotomy

/-! The (9,6) probe exhausts the budget when (9,7) is absent and grades are at most nine. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_no_nine_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoA : ∀ v ∈ H, spokes G H v = 7 → bareDegree G v ≤ 8)
    (huH : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) : False := by
  obtain ⟨I, hIMax⟩ := G.exists_isNIndepSet_indepNum
  have hg := (rank_twelve_no_eight_no_nine_seven_maximum ctx hH hAlpha hSp hB hNoA
    hIMax.isIndepSet (hIMax.card_eq.trans hAlpha)).2
  have hRowSum : (∑ v ∈ bareRow G u ∩ H, bareDegree G v) ≤ 28 := by
    have hCap := sum_le_sum (s := bareRow G u ∩ H) (fun _ hv => hB _ (mem_inter.mp hv).2)
    rw [sum_const, smul_eq_mul] at hCap
    have hRow := (bare_row_cut (G := G) (H := H) u).1
    omega
  have hCheck {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
      (hCases :
        (J.card = 10 ∧ (J ∩ H).card ≤ 5 ∧ 5 ≤ bareContacts G (J \ H) u ∧ 8 ≤ bareContacts G J u) ∨
        (J.card = 11 ∧ (J ∩ H).card ≤ 7 ∧ 4 ≤ bareContacts G (J \ H) u ∧ 7 ≤ bareContacts G J u)) :
      False := by
    have hRet : 0 < bareContacts G (J \ H) u := by
      rcases hCases with ⟨_, _, h, _⟩ | ⟨_, _, h, _⟩ <;> omega
    have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ hRet
    have hCost (v : Fin 67) (hv : v ∈ H) (hv9 : bareDegree G v = 9) :
        1 ≤ 7 - spokes G H v := by
      have h7 := hSp v hv
      by_contra! h
      have := hNoA v hv (by omega)
      omega
    obtain ⟨hUpper, hBudget⟩ := rank_twelve_no_eight_no_nine_seven_budget ctx hH hSp hB hNoA
      hCost hJ (mem_sdiff.mpr ⟨huH, huJ⟩)
    simp [hu6] at hBudget
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    rcases hCases with ⟨hJ10, hWidth, hRet, hAll⟩ | ⟨hJ11, hWidth, hRet, hAll⟩
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal hJ10
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
      omega
  rcases rank_twelve_no_eight_nine_six_successor_dichotomy ctx hH hAlpha hSp huH hu9 hu6 hRowSum
    with ⟨J, hJ, hLocal, hJ10, hWidth, hRet, hAll⟩ | ⟨J, hJ, hLocal, hJ11, hWidth, hRet, hAll⟩
  · exact hCheck hJ hLocal (Or.inl ⟨hJ10, hWidth, hRet, hAll⟩)
  · exact hCheck hJ hLocal (Or.inr ⟨hJ11, hWidth, hRet, hAll⟩)

#print axioms rank_twelve_no_eight_no_nine_seven_no_nine_six
end Erdos151.Order67
