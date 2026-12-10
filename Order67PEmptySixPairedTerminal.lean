import Order67PEmptySixOneHubPair

/-! A mixed terminal keeps the other three mixed leaves when a hub pair exists. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_paired_mixed_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {a b u v : Fin 67} (ha : a ∈ H) (ha8 : spokes G H a = 8)
    (hb : b ∈ H) (hb8 : spokes G H b = 8) (hab : G.Adj a b)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∈ J ∩ X ∧ u ∉ J ∧ (J ∩ X).card = 3 ∧
      (∀ x ∈ U, x ≠ a → x ≠ b → x ≠ u → x ∈ J) ∧
      (∀ x ∈ J ∩ X, bareDegree G x = 9 ∧ spokes G H x = 7) ∧
      (∀ y ∈ X, y ∉ J → 2 ≤ bareContacts G (J ∩ H) y) := by
  intro U X
  have haU : a ∈ U := mem_filter.mpr ⟨ha,ha8⟩
  have hbU : b ∈ U := mem_filter.mpr ⟨hb,hb8⟩
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hRoot (x : Fin 67) (hx : x ∈ U) : ¬ G.Adj u x := by
    intro h
    obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
    have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hu hu8 hv huv x hxH h
    exact hv8 (he ▸ hx8)
  have haNe : a ≠ u := fun he => hRoot b hbU (he ▸ hab)
  have hbNe : b ≠ u := fun he => hRoot a haU (he ▸ hab.symm)
  obtain ⟨J,hJ,hL,hvJ,huJ,hn,ht,hr,hk,hBudget⟩ :=
    noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ,hv⟩
  have hk4 : (J ∩ U).card = 4 := by
    rcases hk with hk | hk
    · exact hk
    · have hUI := (noP_six_bare_mixed_five_geometry hG hNo14 hH hLow hSpokes hAlpha hP hCount
        hu hu8 hJ huJ hvS hv8 huv hk).2.1
      exact (hUI haU hbU hab.ne hab).elim
  have hvX : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩⟩
  have hT3 : (J ∩ X).card = 3 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff,hk4,ht] at hPart
    omega
  have hO2 : (U \ J).card = 2 := by
    have hPart := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk4,show U.card = 6 from hCount] at hPart
    omega
  have hOmitted (z : Fin 67) (hzU : z ∈ U) (hzJ : z ∉ J) (hzu : z ≠ u) :
      U \ J = {z,u} := by
    have hh : ({z,u} : Finset (Fin 67)) ⊆ U \ J := insert_subset (mem_sdiff.mpr ⟨hzU,hzJ⟩)
      (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨huU,huJ⟩))
    exact (eq_of_subset_of_card_le hh (by rw [card_pair hzu,hO2])).symm
  obtain ⟨_,_,hExact,hQuota⟩ :=
    noP_six_bare_mixed_four_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu8 hJ hL huJ hvS huv hn ht hr hk4 hBudget
  refine ⟨J,hJ,hvX,huJ,hT3,?_,?_,?_⟩
  · intro z hz hza hzb hzu
    by_contra hzJ
    have he := hOmitted z hz hzJ hzu
    have hInside (x : Fin 67) (hxU : x ∈ U) (hxz : x ≠ z) (hxu : x ≠ u) : x ∈ J := by
      by_contra hxJ
      have hh : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
      rw [he] at hh
      simp [hxz,hxu] at hh
    exact hJ (hInside a haU hza.symm haNe) (hInside b hbU hzb.symm hbNe) hab.ne hab
  · intro x hx
    obtain ⟨hxJ,hxH,hxU⟩ := mem_inter.mp hx |>.imp_right mem_sdiff.mp
    obtain ⟨h9,h78⟩ := hExact x (mem_inter.mpr ⟨hxJ,hxH⟩)
    exact ⟨h9,h78.resolve_right (fun he => hxU (mem_filter.mpr ⟨hxH,he⟩))⟩
  · intro y hy hyJ
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
    have hyu : y ≠ u := fun he => hyU (he ▸ huU)
    have hh := hQuota y (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩)
    change (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y at hh
    simpa [hyU] using hh

#print axioms noP_six_paired_mixed_terminal
end Erdos151.Order67.ThirteenHighThirteen
