import Order67ThirteenHighTwelveNoPTenMixedSixLeavesRound4
/-! The four non-leaves pair among themselves by actual bare edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_ten_mixed_four_matching_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let L := X.biUnion (fun p => U.filter (Bare G p))
    let M := U \ L
    M.card = 4 ∧ ∀ u ∈ M, ∃! v, v ∈ M ∧ Bare G u v := by
  intro U X L M
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  change L.card = 6 ∧ (U \ L).card = 4 ∧ _ at hSix
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  have hRegular := rank_twelve_no_p_ten_mixed_eights_regular_round4 ctx hH hAlpha hP h10
  refine ⟨ hSix.2.1,?_⟩
  intro u huM
  have huU := (mem_sdiff.mp huM).1
  have huNotL := (mem_sdiff.mp huM).2
  have huH := (mem_filter.mp huU).1
  have hOne : (H.filter (Bare G u)).card = 1 := (hRegular u huU).2.1
  obtain ⟨ v,hvF⟩ := card_pos.mp (by omega : 0 < (H.filter (Bare G u)).card)
  have hvH := (mem_filter.mp hvF).1
  have huv := (mem_filter.mp hvF).2
  have hvU : v ∈ U := by
    by_contra hvNotU
    have hvX : v ∈ X := mem_sdiff.mpr ⟨ hvH,hvNotU⟩
    have huL : u ∈ L := mem_biUnion.mpr ⟨ v,hvX,mem_filter.mpr ⟨ huU,flipBare huv⟩⟩
    exact huNotL huL
  have hvNotL : v ∉ L := by
    intro hvL
    obtain ⟨ p,hpX,hvp⟩ := mem_biUnion.mp hvL
    have hpH := (mem_sdiff.mp hpX).1
    have hvpBare := flipBare (mem_filter.mp hvp).2
    have hvuBare := flipBare huv
    have he := (hStruct.2.2 v hvU u huH hvuBare.1).2 p hpH hvpBare.1
    have hpNotU := (mem_sdiff.mp hpX).2
    exact hpNotU (he ▸ huU)
  have hvM : v ∈ M := mem_sdiff.mpr ⟨ hvU,hvNotL⟩
  refine ⟨ v,⟨ hvM,huv⟩,?_⟩
  intro t ht
  have htH := (mem_filter.mp (mem_sdiff.mp ht.1).1).1
  exact ((hStruct.2.2 u huU v hvH huv.1).2 t htH ht.2.1)
#print axioms rank_twelve_no_p_ten_mixed_four_matching_round4
end Erdos151.Order67
