import Order67ThirteenHighTenMAtMostTwoNoSelectedCallerRound4
/-! A two-unit budget remains away from the marked centre. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_pinned_omitted_excess_budget_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    {z w : Fin 67} {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ10 : J.card = 10)
    (hzJ : z ∉ J) (hKeep : 6 ≤ bareContacts G J z)
    (hwJ : w ∈ J) (hwH : w ∈ H) (hw8 : bareDegree G w = 8)
    (hWidth : (J ∩ H).card = 5) :
    (∑ a ∈ (univ \ J).erase z, (bareContacts G J a - 2)) ≤ 2 := by
  have hwT : w ∈ J ∩ H := mem_inter.mpr ⟨hwJ, hwH⟩
  have hHigh : (∑ a ∈ J ∩ H, bareDegree G a) ≤ 44 := by
    have he : (∑ a ∈ (J ∩ H).erase w, bareDegree G a) ≤ 9 * ((J ∩ H).erase w).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := (J ∩ H).erase w) (fun a ha => hB a (mem_inter.mp (mem_of_mem_erase ha)).2)
    have hs := sum_erase_add (s := J ∩ H) (f := bareDegree G) hwT
    rw [hw8] at hs
    rw [card_erase_of_mem hwT, hWidth] at he
    omega
  have hLowCard : (J \ H).card = 5 := by have h := card_sdiff_add_card_inter J H; omega
  have hLowSum : (∑ a ∈ J \ H, bareDegree G a) ≤ 25 := by
    have h : (∑ a ∈ J \ H, bareDegree G a) ≤ 5 * (J \ H).card := by
      simpa [Nat.mul_comm] using sum_le_sum (s := J \ H) (fun a ha => hLow a (mem_sdiff.mp ha).2)
    omega
  have hCut := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hFloor := effective_floor_at_local_ten hG hNo14 hJ hLocal hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  have hzMem : z ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _, hzJ⟩
  have hExcess := sum_erase_add (s := univ \ J) (f := fun a => bareContacts G J a - 2) hzMem
  omega
#print axioms thirteen_ten_pinned_omitted_excess_budget_round4
end
end Erdos151.Order67.ElevenHighThirteen
