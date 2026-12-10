import Order67ThirteenHighTwelveElevenThreeLocalNoATwoOldNeighbors

/-! No (10,6) external high in the no-A/no-old-ten branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ x ∈ H, x ≠ u → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hNoTen : ∀ x ∈ bareRow G u ∩ H, bareDegree G x ≠ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw6 : spokes G H w = 6) : False := by
  obtain ⟨a, b, hab, haS, hbS, hwa, hwb, ha9, ha6, hb9, hb6⟩ :=
    rank_twelve_eleven_three_local_no_a_no_ten_external_two_nine_six c hH hAlpha hSpokes
      huH hu11 hu3 hNoA hNoTen hw
  let C := bareRow G w
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hCH4 : (C ∩ H).card = 4 := by
    have hh := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hh
    omega
  have haC : a ∈ C ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwa⟩, (mem_inter.mp haS).2⟩
  have hbC : b ∈ C ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwb⟩, (mem_inter.mp hbS).2⟩
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    obtain ⟨v, hvC, hv11⟩ := rank_twelve_local_ten_six_has_eleven_high_neighbor c hH hAlpha hSpokes
      hwH hw10 hw6 hLocal
    have hvH := (mem_inter.mp hvC).2
    have hvu : v = u := by
      by_contra hn
      have hh := hUnique v hvH hn
      omega
    subst v
    have hwu := (mem_filter.mp (mem_inter.mp hvC).1).2
    exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwu.1.symm, fun ⟨x, hux, hwx⟩ => hwu.2 ⟨x, hwx, hux⟩⟩⟩)
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hRetOld : bareContacts G (C \ H) w = 6 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 5 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 9 ≤ bareContacts G I w := by omega
  have hChain : EnlargementChain C I 1 := .step hStep.size hStep.lost (.refl I)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  by_cases hSmall : (I ∩ H).card ≤ 5
  · exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes
      hwH hI hI11 hSmall hRet (by omega)
  · have hLost : ((C ∩ H) \ I).card = 0 := by omega
    have hKeep : C ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    exact rank_twelve_eleven_two_nine_six_retaining_five_low_nine_total_impossible c hH hAlpha hSpokes
      hwH hI hI11 (by omega) hRet hTotal
      (mem_inter.mpr ⟨hKeep haC, (mem_inter.mp haS).2⟩)
      (mem_inter.mpr ⟨hKeep hbC, (mem_inter.mp hbS).2⟩) hab ha9 ha6 hb9 hb6

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_ten_six
end Erdos151.Order67
