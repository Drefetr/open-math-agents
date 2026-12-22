import Order67ThirteenHighTwelveMarkedArithmetic
import Order67ThirteenHighTwelveNoPMarked

/-! Endpoint obstruction for a nonbare low neighbor under the Section 2 pointwise cap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)


open Classical in
theorem gen03_no_low_witness_endpoint
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hm : (H.filter (fun y => spokes G H y = 8)).card ≤ 5)
    (hGrade : ∀ y ∈ H, bareDegree G y ≤ 9 + (7 - spokes G H y))
    (hpH : p ∈ H) (hpNotMark : spokes G H p ≠ 8)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hpJ : p ∉ J)
    (hn : 10 ≤ J.card) (hn12 : J.card ≤ 12)
    (hWidth : (J ∩ H).card + 18 ≤ 2 * J.card)
    (hRet : 17 ≤ bareContacts G (J \ H) p + J.card)
    (hTot : 19 ≤ bareContacts G J p + J.card) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let L := J \ H
  let δ := ∑ y ∈ S, (7 - spokes G H y)
  let W := ∑ y ∈ J, bareDegree G y
  have hCard := card_sdiff_add_card_inter J H
  change L.card + S.card = J.card at hCard
  have hSumHigh : (∑ y ∈ S, bareDegree G y) ≤ 9 * S.card + δ := by
    have hh := sum_le_sum (s := S) (fun y hy => hGrade y (mem_inter.mp hy).2)
    simpa [sum_add_distrib,δ,Nat.mul_comm] using hh
  have hSumHighMax : (∑ y ∈ S, bareDegree G y) ≤ 12 * S.card := by
    have hh := sum_le_sum (s := S) (fun y _ => (bare_degree_le_independence_number G y).trans hAlpha.le)
    simpa [Nat.mul_comm] using hh
  have hSumLow : (∑ y ∈ L, bareDegree G y) ≤ 5 * L.card := by
    have hh := sum_le_sum (s := L) (fun y hy => ctx.lowGrade y (mem_sdiff.mp hy).2)
    simpa [Nat.mul_comm] using hh
  have hPart := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ y ∈ L, bareDegree G y) + (∑ y ∈ S, bareDegree G y) = W at hPart
  have hRawCap : W ≤ 5 * J.card + 4 * S.card + δ := by omega
  have hMax : W ≤ 5 * J.card + 7 * S.card := by omega
  have hk : (J ∩ U).card ≤ U.card := card_le_card inter_subset_right
  obtain ⟨f,hFloorCase,hFloor⟩ : ∃ f, MarkedArithmetic.Floor J.card f ∧ f ≤ effective G J := by
    have hRange : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 := by omega
    rcases hRange with h10 | h11 | h12
    · exact ⟨63,Or.inr (Or.inl ⟨h10,rfl⟩),effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal h10⟩
    · exact ⟨74,Or.inr (Or.inr (Or.inl ⟨h11,rfl⟩)),effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal h11⟩
    · exact ⟨84,Or.inr (Or.inr (Or.inr ⟨h12,rfl⟩)),effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12⟩
  have hRawEq := bareDegree_sum_eq_effective_add_excess hJ
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hpJ⟩)
  change W = effective G J + _ at hRawEq
  have hRaw : f + 17 ≤ W + J.card := by omega
  change 17 ≤ bareContacts G L p + J.card at hRet
  have hBudget := rank_twelve_no_p_marked_crossing_budget ctx hH hAlpha hP hJ hpH hpJ hFloor
  change f + U.card + bareContacts G L p + δ + _ + _ ≤ 5 * J.card + 26 +
    (if spokes G H p = 8 then 1 else 0) + 2 * (J ∩ U).card at hBudget
  rw [if_neg hpNotMark] at hBudget
  have hCross : f + U.card + 17 + δ ≤ 6 * J.card + 26 + 2 * (J ∩ U).card := by omega
  exact MarkedArithmetic.no_low_witness (m := U.card) (n := J.card) (f := f)
    (s := S.card) (k := (J ∩ U).card) (W := W) (d := δ)
    hm hk hFloorCase hn hWidth hRaw hRawCap hMax hCross

#print axioms gen03_no_low_witness_endpoint
end Erdos151.Order67
