import Order67ThirteenHighTwelveNoPSixZeroFiveGeometry

/-! At most one pair of eight-spoke hubs can be adjacent. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_mark_edges_incident_to_one_mark
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ z ∈ U, ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → a = z ∨ b = z := by
  intro U
  obtain ⟨v,hvX,u,huU,hvu⟩ := rank_twelve_no_p_six_has_bare_mixed_edge ctx hH hAlpha hP hCount
  obtain ⟨hu,hu8⟩ := mem_filter.mp huU
  obtain ⟨hv,hvNot⟩ := mem_sdiff.mp hvX
  have hv8 : spokes G H v ≠ 8 := fun h => hvNot (mem_filter.mpr ⟨hv,h⟩)
  have huv : Bare G u v := RankTwelveCrossing.flipBare hvu
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,_,hk,_⟩ :=
    rank_twelve_no_p_six_bare_edge_terminal_budget ctx hH hAlpha hP hCount hu hu8 hv huv
  have hRoot (a : Fin 67) (ha : a ∈ U) : ¬ G.Adj u a := by
    intro h
    have haH := (mem_filter.mp ha).1
    have he := rank_twelve_no_eight_ten_eight_spoke_bare_mate_unique ctx hH hAlpha hP hu hu8 hv haH huv h
    exact hv8 (he ▸ (mem_filter.mp ha).2)
  rcases hk with h4 | h5
  · have hNum := card_sdiff_add_card_inter U J
    change (J ∩ U).card = 4 at h4
    rw [inter_comm U J,h4,show U.card = 6 from hCount] at hNum
    have huO : u ∈ U \ J := mem_sdiff.mpr ⟨huU,huJ⟩
    have hEr : ((U \ J).erase u).card = 1 := by rw [card_erase_of_mem huO]; omega
    obtain ⟨z,hz⟩ := card_eq_one.mp hEr
    have hzO : z ∈ (U \ J).erase u := hz.symm ▸ mem_singleton_self z
    have hzU := (mem_sdiff.mp (mem_of_mem_erase hzO)).1
    have hAll (a : Fin 67) (ha : a ∈ U) (haJ : a ∉ J) : a = u ∨ a = z := by
      by_cases hau : a = u
      · exact Or.inl hau
      · have h : a ∈ (U \ J).erase u := mem_erase.mpr ⟨hau,mem_sdiff.mpr ⟨ha,haJ⟩⟩
        rw [hz] at h
        exact Or.inr (mem_singleton.mp h)
    refine ⟨z,hzU,?_⟩
    intro a ha b hb hab
    by_cases haJ : a ∈ J
    · have hbJ : b ∉ J := fun hbJ => hJ haJ hbJ hab.ne hab
      rcases hAll b hb hbJ with rfl | hbz
      · exact (hRoot a ha hab.symm).elim
      · exact Or.inr hbz
    · rcases hAll a ha haJ with rfl | haz
      · exact (hRoot b hb hab).elim
      · exact Or.inl haz
  · obtain ⟨_,hUI,_,_⟩ := rank_twelve_no_p_six_mixed_five_geometry ctx hH hAlpha hP hCount hu hu8 hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) hv8 huv h5
    exact ⟨u,huU,fun a ha b hb hab => (hUI ha hb hab.ne hab).elim⟩

#print axioms rank_twelve_no_p_six_mark_edges_incident_to_one_mark
end Erdos151.Order67