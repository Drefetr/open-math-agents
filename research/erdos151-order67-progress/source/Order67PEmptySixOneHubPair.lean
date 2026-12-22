import Order67PEmptySixAllHubsLeaf

/-! At most one pair of eight-spoke hubs can be adjacent. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_hub_edges_incident_to_one_hub
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ z ∈ U, ∀ a ∈ U, ∀ b ∈ U, G.Adj a b → a = z ∨ b = z := by
  intro U
  obtain ⟨x,hx,hx8,y,hy,hy8,hxy⟩ :=
    noP_six_forces_ordinary_mixed_edge hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨u,hu,hu8,v,hv,hv8,huv⟩ :=
    noP_six_ordinary_mixed_forces_bare_mixed hG hNo14 hH hLow hSpokes hAlpha hP hCount hx hx8 hy hy8 hxy
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,_,hk,_⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hRoot (a : Fin 67) (ha : a ∈ U) : ¬ G.Adj u a := by
    intro h
    have haH := (mem_filter.mp ha).1
    have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hu hu8 hv huv a haH h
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
  · obtain ⟨_,hUI,_,_⟩ := noP_six_bare_mixed_five_geometry hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hu hu8 hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) hv8 huv h5
    exact ⟨u,huU,fun a ha b hb hab => (hUI ha hb hab.ne hab).elim⟩

#print axioms noP_six_hub_edges_incident_to_one_hub
end Erdos151.Order67.ThirteenHighThirteen