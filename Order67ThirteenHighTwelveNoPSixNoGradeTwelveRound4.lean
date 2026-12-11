import Order67ThirteenHighTwelveNoPSixBareMixedTerminalRound4

/-! A degree-twelve high necessarily has an eight-spoke bare leaf, but such a leaf's terminal forbids it. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_excludes_grade_twelve_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv12 : bareDegree G v = 12) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hv4 := rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hvH hv12
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hvH,fun h => by have hh := (mem_filter.mp h).2; omega⟩
  have hU : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hU,hH,show U.card = 6 from h6]
  have hHigh : 8 ≤ bareContacts G H v := by
    obtain ⟨hh,_⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
    rw [hv12] at hh
    omega
  have hLeaf : ∃ u ∈ U, Bare G v u := by
    by_contra! hn
    have hSub : H.filter (Bare G v) ⊆ X.erase v := by
      intro u hu
      obtain ⟨huH,hvu⟩ := mem_filter.mp hu
      have huv : u ≠ v := fun he => hvu.1.ne he.symm
      exact mem_erase.mpr ⟨huv,mem_sdiff.mpr ⟨huH,fun huU => hn u huU hvu⟩⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hvX,hX7] at hh
    change bareContacts G H v ≤ 6 at hh
    omega
  obtain ⟨u,huU,hvu⟩ := hLeaf
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
    rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH (flipBare hvu)
  have hEach := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hvH⟩)
  change 7 - spokes G H v ≤ (∑ x ∈ J ∩ H, (7 - spokes G H x)) at hEach
  omega

#print axioms rank_twelve_no_p_six_excludes_grade_twelve_round4
end Erdos151.Order67
