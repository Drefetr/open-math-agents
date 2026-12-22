import Order67ThirteenHighTwelveNoPSixFiveMarksUniqueARound4
import Order67ThirteenHighTwelveNoPSixTenSevenHighNeighborsRound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalRetainsRound4
import Order67ThirteenHighTwelveNoPSixTenSevenTerminalSelectedARound4

/-! A ten-seven high with one marked leaf has a ten-seven bare high neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_six_ten_seven_one_leaf_unique_pair_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv10 : bareDegree G v = 10) (hv7 : spokes G H v = 7)
    (hLeaf : (bareRow G v ∩ H.filter (fun y => spokes G H y = 8)).card = 1) :
    ∃ x ∈ H, Bare G v x ∧ bareDegree G x = 10 ∧ spokes G H x = 7 ∧
      (bareRow G x ∩ H.filter (fun y => spokes G H y = 8)).card = 1 ∧
      (∀ y ∈ H, Bare G v y → bareDegree G y = 10 → spokes G H y = 7 → y = x) := by
  let U := H.filter fun y => spokes G H y = 8
  let R := bareRow G v ∩ H
  let RX := R \ U
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hS7,hK5,hKeep,hGradesU,hGradesX,hD,hContact,hRaw,hEff⟩ :=
    rank_twelve_no_p_six_ten_seven_terminal_retains_round4 ctx hH hAlpha hP h6 hvH hv10 hv7
  let E := (J ∩ H) \ (J ∩ U)
  have hTS : J ∩ U ⊆ J ∩ H := inter_subset_inter_left (filter_subset _ _)
  have hE2 : E.card = 2 := by
    change ((J ∩ H) \ (J ∩ U)).card = 2
    rw [card_sdiff_of_subset hTS,hS7,hK5]
  have hR3 : R.card = 3 := by
    have hh := (ManyHigh.bare_row_cut (G := G) (H := H) v).1
    change R.card + spokes G H v = bareDegree G v at hh
    omega
  have hRU : (R ∩ U).card = 1 := by
    have he : R ∩ U = bareRow G v ∩ U := by
      ext x
      simp only [R,mem_inter]
      constructor
      · rintro ⟨⟨hx,hh⟩,hu⟩; exact ⟨hx,hu⟩
      · rintro ⟨hx,hu⟩; exact ⟨⟨hx,(mem_filter.mp hu).1⟩,hu⟩
    rw [he]
    exact hLeaf
  have hRX2 : RX.card = 2 := by
    have hh := card_sdiff_add_card_inter R U
    change RX.card + (R ∩ U).card = R.card at hh
    omega
  have hSub : RX ⊆ E := by
    intro x hx
    obtain ⟨hxR,hxU⟩ := mem_sdiff.mp hx
    obtain ⟨hxRow,hxH⟩ := mem_inter.mp hxR
    have hxJ := hKeep hxR
    exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,fun hh => hxU (mem_inter.mp hh).2⟩
  have hEq : RX = E := eq_of_subset_of_card_le hSub (by omega)
  obtain ⟨x,hxS,hx10,hx7⟩ := rank_twelve_no_p_six_ten_seven_terminal_selects_ten_seven_round4
    ctx hH hAlpha hP h6 hJ12 hS7 hK5 hRaw hD
  have hxE : x ∈ E := by
    refine mem_sdiff.mpr ⟨hxS,?_⟩
    intro hh
    have hx8 := (mem_filter.mp (mem_inter.mp hh).2).2
    omega
  have hxRX : x ∈ RX := hEq.symm ▸ hxE
  have hxRow : x ∈ bareRow G v := (mem_inter.mp (mem_sdiff.mp hxRX).1).1
  have hxH := (mem_inter.mp hxS).2
  have hxJ := (mem_inter.mp hxS).1
  have hX := rank_twelve_no_p_six_ten_seven_high_neighbors_round4 ctx hH hAlpha hP h6 hxH hx10 hx7
  change 1 ≤ (bareRow G x ∩ U).card ∧ _ at hX
  have hSubX : bareRow G x ∩ U ⊆ U \ J := by
    intro y hy
    have hxy := (mem_filter.mp (mem_inter.mp hy).1).2
    exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2,fun hyJ => hJ hxJ hyJ hxy.1.ne hxy.1⟩
  have hXcap := card_le_card hSubX
  have hCut := card_sdiff_add_card_inter U J
  rw [inter_comm] at hCut
  change (U \ J).card + (J ∩ U).card = U.card at hCut
  change (J ∩ U).card = 5 at hK5
  change U.card = 6 at h6
  have hXone : (bareRow G x ∩ U).card = 1 := by omega
  have hUnique : ∀ y ∈ H, Bare G v y → bareDegree G y = 10 → spokes G H y = 7 → y = x := by
    intro y hyH hvy hy10 hy7
    have hyRow : y ∈ bareRow G v := mem_filter.mpr ⟨mem_univ _,hvy⟩
    have hyJ := hKeep (mem_inter.mpr ⟨hyRow,hyH⟩)
    exact rank_twelve_no_p_six_five_marks_unique_ten_seven_round4 ctx hH hAlpha hP h6 hJ hK5
      hyJ hyH hy10 hy7 hxJ hxH hx10 hx7
  exact ⟨x,hxH,(mem_filter.mp hxRow).2,hx10,hx7,hXone,hUnique⟩

#print axioms rank_twelve_no_p_six_ten_seven_one_leaf_unique_pair_round4
end Erdos151.Order67
