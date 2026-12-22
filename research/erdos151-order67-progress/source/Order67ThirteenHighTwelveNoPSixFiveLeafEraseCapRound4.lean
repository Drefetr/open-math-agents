import Order67ThirteenHighTwelveNoPSixRaw89HubHighExcessNoLowRound4

/-! Five choices of omitted leaf turn all four-leaf contact caps into a global cap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open Classical in
theorem rank_twelve_no_p_six_five_leaf_erase_cap_round4
    {L S : Finset (Fin 67)} (hSub : S ⊆ L) (hL5 : L.card = 5)
    (hCap : ∀ u ∈ L, (S.erase u).card ≤ 2) : S.card ≤ 2 := by
  by_contra! hn
  obtain ⟨u,huS⟩ := card_pos.mp (by omega : 0 < S.card)
  have huL := hSub huS
  have hh := hCap u huL
  rw [card_erase_of_mem huS] at hh
  have hS3 : S.card = 3 := by omega
  have hDiff : 0 < (L \ S).card := by rw [card_sdiff_of_subset hSub,hL5,hS3]; omega
  obtain ⟨v,hv⟩ := card_pos.mp hDiff
  obtain ⟨hvL,hvS⟩ := mem_sdiff.mp hv
  have hh := hCap v hvL
  rw [erase_eq_of_notMem hvS,hS3] at hh
  omega

#print axioms rank_twelve_no_p_six_five_leaf_erase_cap_round4
end Erdos151.Order67
