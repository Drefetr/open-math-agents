import Order67ThirteenHighTwelveNoPSixElevenFewLeavesRound4
import Order67ThirteenHighTwelveNoPSixNoGradeTwelveRound4

/-! No high vertex has bare degree eleven in the six-mark branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)
open RankTwelveCrossing (flipBare)
open Classical in
theorem rank_twelve_no_p_six_excludes_grade_eleven_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h6 : (H.filter fun y => spokes G H y = 8).card = 6)
    (hvH : v ∈ H) (hv11 : bareDegree G v = 11) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hvCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hvH
  have hvNot6 : spokes G H v ≠ 6 := fun hc => rank_twelve_no_p_six_excludes_eleven_six_round4 ctx hH hAlpha hP h6 hvH hv11 hc
  have hvLe5 : spokes G H v ≤ 5 := by omega
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hvH,fun h => by have hh := (mem_filter.mp h).2; omega⟩
  have hU : U ⊆ H := filter_subset _ _
  have hX7 : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hU,hH,show U.card = 6 from h6]
  by_cases hLeaf : ∃ u ∈ U, Bare G v u
  · obtain ⟨u,huU,hvu⟩ := hLeaf
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    obtain ⟨J,hJ,hLoc,hJ12,hChain,hvJ,hWidth,hR,hK,hD⟩ :=
      rank_twelve_no_p_six_bare_mixed_terminal_round4 ctx hH hAlpha hP h6 huH hu8 hvH (flipBare hvu)
    have hEach := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hvH⟩)
    change 7 - spokes G H v ≤ (∑ x ∈ J ∩ H, (7 - spokes G H x)) at hEach
    have hv5 : spokes G H v = 5 := by omega
    change (J ∩ U).card ≤ 5 at hK
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 8 ≤ 2 * (J ∩ U).card at hD
    have hK5 : (J ∩ U).card = 5 := by omega
    have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
    have hSub : J ∩ U ⊆ U.erase u := by
      intro x hx
      exact mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hEq : J ∩ U = U.erase u := by
      apply eq_of_subset_of_card_le hSub
      rw [card_erase_of_mem huU,show U.card = 6 from h6,hK5]
    have hOne : (bareRow G v ∩ U).card ≤ 1 := by
      have hSub1 : bareRow G v ∩ U ⊆ {u} := by
        intro y hy
        by_contra hyu
        have hyNe : y ≠ u := by simpa using hyu
        have hyJ : y ∈ J := (mem_inter.mp (hEq.symm ▸ mem_erase.mpr ⟨hyNe,(mem_inter.mp hy).2⟩)).1
        have hvy := (mem_filter.mp (mem_inter.mp hy).1).2
        exact hJ hvJ hyJ hvy.1.ne hvy.1
      have hh := card_le_card hSub1
      simpa using hh
    exact rank_twelve_no_p_six_eleven_five_few_leaves_impossible_round4 ctx hH hAlpha hP h6 hvH hv11 hv5 hOne
  · have hSub : H.filter (Bare G v) ⊆ X.erase v := by
      intro u hu
      obtain ⟨huH,hvu⟩ := mem_filter.mp hu
      have huv : u ≠ v := fun he => hvu.1.ne he.symm
      exact mem_erase.mpr ⟨huv,mem_sdiff.mpr ⟨huH,fun huU => hLeaf ⟨u,huU,hvu⟩⟩⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hvX,hX7] at hh
    change bareContacts G H v ≤ 6 at hh
    obtain ⟨hCut,_⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
    rw [hv11] at hCut
    have hv5 : spokes G H v = 5 := by omega
    have hOne : (bareRow G v ∩ U).card ≤ 1 := by
      have hz : bareRow G v ∩ U = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        exact hLeaf ⟨u,(mem_inter.mp hu).2,(mem_filter.mp (mem_inter.mp hu).1).2⟩
      simp [hz]
    exact rank_twelve_no_p_six_eleven_five_few_leaves_impossible_round4 ctx hH hAlpha hP h6 hvH hv11 hv5 hOne

#print axioms rank_twelve_no_p_six_excludes_grade_eleven_round4
end Erdos151.Order67
