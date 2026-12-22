import Order67ThirteenHighTwelveNoPTenMixedFiveLeavesRound4
import Order67ThirteenHighTwelveNoPTenMixedMatchingIndepCapRound4
/-! A six-eight-high saturated independent set selects four leaves and two matched highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_six_shape_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (hJ : G.IsIndepSet J) (hCap : ∀ l ∉ H, bareContacts G (J ∩ H) l ≤ 2)
    (hJ6 : (J ∩ (H.filter fun x => spokes G H x = 8)).card = 6) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let L := X.biUnion (fun p => U.filter (Bare G p))
    let M := U \ L
    (J ∩ L).card = 4 ∧ (J ∩ M).card = 2 := by
  intro U X L M
  have hLow := rank_twelve_no_p_ten_mixed_five_leaves_impossible_round4 ctx hH hAlpha hP h10 hCap
  have hMatch := rank_twelve_no_p_ten_mixed_matching_indep_cap_round4 ctx hH hAlpha hP h10 hJ
  change (J ∩ L).card ≤ 4 at hLow
  change (J ∩ M).card ≤ 2 at hMatch
  have hLU : L ⊆ U := by
    intro x hx
    obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hx).1
  have hUnion : J ∩ U = (J ∩ L) ∪ (J ∩ M) := by
    ext x
    simp only [M,mem_inter,mem_union,mem_sdiff]
    constructor
    · rintro ⟨hxJ,hxU⟩
      by_cases hxL : x ∈ L
      · exact Or.inl ⟨hxJ,hxL⟩
      · exact Or.inr ⟨hxJ,hxU,hxL⟩
    · rintro (⟨hxJ,hxL⟩ | ⟨hxJ,hxU,hxL⟩)
      · exact ⟨hxJ,hLU hxL⟩
      · exact ⟨hxJ,hxU⟩
  have hUpper := card_union_le (J ∩ L) (J ∩ M)
  rw [← hUnion] at hUpper
  change (J ∩ U).card = 6 at hJ6
  omega
#print axioms rank_twelve_no_p_ten_mixed_six_shape_round4
end Erdos151.Order67
