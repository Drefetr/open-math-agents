import Order67PEmptyFourMixedLeafNoOne
import Order67PEmptyFourInactiveEleven
import Order67PEmptySevenMixedPair

/-! A four-hub bare-leaf eleven-terminal must have exactly two selected hubs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_four_mixed_leaf_two_or_twelve
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      ((J.card = 11 ∧ (J ∩ H).card = 5 ∧ bareContacts G (J \ H) u = 6 ∧ (J ∩ U).card = 2 ∧
        (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
        (∀ x ∈ J ∩ X, (bareDegree G x = 10 ∧ spokes G H x = 7) ∨
          (bareDegree G x = 11 ∧ spokes G H x = 5)) ∧
        ((J ∩ X).filter (fun x => bareDegree G x = 11)).card + 1 = (J ∩ U).card ∧
        (∀ x ∈ (H \ J).erase u,
          bareContacts G (J ∩ H) x = if x ∈ U then 1 else 2) ∧
        (∀ x, x ≠ u → bareContacts G J x ≤ 2)) ∨
       (J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧ (J ∩ U).card = 3 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) = 0)) := by
  intro U X
  obtain ⟨J,hJ,hLoc,hvJ,huJ,h⟩ :=
    noP_four_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hv huv
  refine ⟨J,hJ,hLoc,hvJ,huJ,?_⟩
  rcases h with ⟨hn,ht,hr,hU9,hXType,hDCount,hCut,hOff⟩ | h
  swap
  · exact Or.inr h
  let D := (J ∩ X).filter fun x => bareDegree G x = 11
  let k := (J ∩ U).card
  change D.card + 1 = k at hDCount
  have hU4 : U.card = 4 := hCount
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
    mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
  have hk3 : k ≤ 3 := by
    have hh := card_le_card hSub
    rw [card_erase_of_mem huU,hU4] at hh
    exact hh
  have hNot1 : k ≠ 1 := by
    intro hk
    have h0 : D.card = 0 := by omega
    have hA (x : Fin 67) (hx : x ∈ J ∩ X) : bareDegree G x = 10 ∧ spokes G H x = 7 := by
      rcases hXType x hx with he | he
      · exact he
      · have hh : 0 < D.card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,he.1⟩⟩
        omega
    exact noP_four_mixed_eleven_not_one_hub hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu8 hJ ht
      hU9 hA hCut hk
  have hNot3 : k ≠ 3 := by
    intro hk
    have hAll : J ∩ U = U.erase u := eq_of_subset_of_card_le hSub (by
      rw [card_erase_of_mem huU,hU4]
      exact hk.ge)
    have hd : D.card = 2 := by omega
    obtain ⟨x,hxD⟩ := card_pos.mp (show 0 < (D.erase v).card by
      by_cases hvD : v ∈ D
      · rw [card_erase_of_mem hvD,hd]; decide
      · rw [erase_eq_of_notMem hvD,hd]; decide)
    obtain ⟨hxv,hxD⟩ := mem_erase.mp hxD
    obtain ⟨hxT,hx11⟩ := mem_filter.mp hxD
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hxT).imp_right mem_sdiff.mp
    have hx5 : spokes G H x = 5 := by
      rcases hXType x hxT with h | h
      · have hh := h.1
        omega
      · exact h.2
    have hInactive (y : Fin 67) (hyH : y ∈ H) (hy8 : spokes G H y = 8) : ¬ Bare G x y := by
      intro hxy
      by_cases hyu : y = u
      · subst y
        exact hxv (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
          hu hu8 hv huv x hxH hxy.1.symm)
      · have hyJ : y ∈ J := (mem_inter.mp (hAll.symm ▸ mem_erase.mpr ⟨hyu,mem_filter.mpr ⟨hyH,hy8⟩⟩)).1
        exact hJ hxJ hyJ hxy.1.ne hxy.1
    have h3 := noP_four_inactive_grade_eleven_spokes_le_three hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hxH hx11 hInactive
    omega
  exact Or.inl ⟨hn,ht,hr,by change k = 2; omega,hU9,hXType,hDCount,hCut,hOff⟩

#print axioms noP_four_mixed_leaf_two_or_twelve
end Erdos151.Order67.ThirteenHighThirteen
