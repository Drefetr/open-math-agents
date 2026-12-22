import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalATen

/-! An external (9,7) with an old neighbor reaches a local eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_eleven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw9 : bareDegree G w = 9)
    (hw7 : spokes G H w = 7) (hs : s ∈ bareRow G u ∩ H) (hws : Bare G w s) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ u ∉ J ∧ (bareRow G w ∩ H) ⊆ J ∧
      5 ≤ bareContacts G (J \ H) w ∧ 7 ≤ bareContacts G J w := by
  let C := bareRow G w
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC9 : C.card = 9 := (bare_row_card w).trans hw9
  have hC2 : (C ∩ H).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hOld : bareContacts G (C \ H) w = 7 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 9 := by
    change (C.filter (Bare G w)).card = 9
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC9]
  have hNot := rank_twelve_eleven_three_unique_hub_external_nine_seven_nonlocal
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hw hw9 hw7
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hC hNot
  have hI10 : I.card = 10 := by rw [hStep.size, hC9]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 6 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 8 ≤ bareContacts G I w := by omega
  have hChain : EnlargementChain C I 1 := .step hStep.size hStep.lost (.refl I)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hNotI : ¬ OrdinaryLocal G I := by
    intro hLocal
    by_cases hSmall : (I ∩ H).card ≤ 3
    · exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
        hwH hI hLocal hI10 hSmall hRet hTotal
    · have hFour : (I ∩ H).card = 4 := by omega
      have hLost : ((C ∩ H) \ I).card = 0 := by omega
      have hKeep : C ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
      have hsI : s ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hws ⟩, (mem_inter.mp hs).2 ⟩)
      have huI : u ∉ I := by
        intro huI
        have hus := (mem_filter.mp (mem_inter.mp hs).1).2.1
        exact hI huI hsI hus.ne hus
      have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
      exact rank_twelve_eleven_three_unique_hub_no_local_ten_eight_contacts c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hI hLocal hI10 huI (by omega) hwI hTotal
  obtain ⟨ J, hJ, hStepJ ⟩ := exists_ordinary_enlargement_step hI hNotI
  have hJ11 : J.card = 11 := by rw [hStepJ.size, hI10]
  have hDropJ := low_contacts_drop_at_most_one (H := H) w hStepJ
  have hAllDropJ := low_contacts_drop_at_most_one (H := ∅) w hStepJ
  simp only [sdiff_empty] at hAllDropJ
  have hRetJ : 5 ≤ bareContacts G (J \ H) w := by omega
  have hTotalJ : 7 ≤ bareContacts G J w := by omega
  have hChainJ : EnlargementChain C J 2 := .step hStep.size hStep.lost (.step hStepJ.size hStepJ.lost (.refl J))
  have hWidthJ := enlargement_chain_high_count (H := H) hChainJ
  have hJ6 : (J ∩ H).card = 6 := by
    by_contra hn
    have hs : (J ∩ H).card ≤ 5 := by omega
    exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes
      hwH hJ hJ11 hs hRetJ hTotalJ
  have hLostJ : ((C ∩ H) \ J).card = 0 := by omega
  have hKeepJ : C ∩ H ⊆ J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLostJ)
  have hsJ : s ∈ J := hKeepJ (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hws ⟩, (mem_inter.mp hs).2 ⟩)
  have huJ : u ∉ J := by
    intro huJ
    have hus := (mem_filter.mp (mem_inter.mp hs).1).2.1
    exact hJ huJ hsJ hus.ne hus
  have hLocal := retained_contacts_local_of_successor_cap hwH hJ (k := 2) (by omega)
    (fun K hK hKsize hwK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hwK)
  exact ⟨ J, hJ, hLocal, hJ11, hJ6, huJ, hKeepJ, hRetJ, hTotalJ ⟩

#print axioms rank_twelve_eleven_three_unique_hub_external_a_eleven
end Erdos151.Order67
