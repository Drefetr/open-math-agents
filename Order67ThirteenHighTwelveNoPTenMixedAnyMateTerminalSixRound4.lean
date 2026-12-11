import Order67ThirteenHighTwelveNoPTenMixedFiveLeavesRound4
import Order67ThirteenHighTwelveNoPTenMixedMatchingIndepCapRound4
import Order67ThirteenHighTwelveNoPTenMixedAnyMateTerminalRound4
/-! Every such saturated successor has exactly six selected eight-spoke highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_any_mate_terminal_six_round4
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hvH : v ∈ H) (hvJ : v ∈ J) (huv : Bare G u v)
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ7 : (J ∩ H).card = 7)
    (hRet : bareContacts G (J \ H) u = 5) :
    let U := H.filter (fun x => spokes G H x = 8)
    (J ∩ U).card = 6 := by
  intro U
  let X := H \ U
  let L := X.biUnion (fun p => U.filter (Bare G p))
  let M := U \ L
  have hTerm := rank_twelve_no_p_ten_mixed_any_mate_terminal_round4 ctx hH hAlpha hP h10 huH hu8 hvH hvJ huv hJ hJ12 hJ7 hRet
  have hLower : 6 ≤ (J ∩ U).card := hTerm.2.2.1
  have hLow := rank_twelve_no_p_ten_mixed_five_leaves_impossible_round4 ctx hH hAlpha hP h10 hTerm.2.2.2.2.2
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
  omega
#print axioms rank_twelve_no_p_ten_mixed_any_mate_terminal_six_round4
end Erdos151.Order67
