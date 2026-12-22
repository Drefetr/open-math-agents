import Order67ThirteenHighTwelveElevenThreeLocalNoAExternalNineTen

/-! No external (9,7) high in the unique-hub no-A branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hNoA : ∀ y ∈ bareRow G u ∩ H, ¬ (bareDegree G y = 9 ∧ spokes G H y = 7))
    (hNoTen : ∀ y ∈ bareRow G u ∩ H, bareDegree G y ≠ 10)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw9 : bareDegree G w = 9)
    (hw7 : spokes G H w = 7) : False := by
  obtain ⟨a, b, hab, haS, hbS, hwa, hwb, ha9, ha6, hb9, hb6⟩ :=
    rank_twelve_eleven_three_local_no_a_no_ten_external_two_nine_six c hH hAlpha hSpokes
      huH hu11 hu3 hNoA hNoTen hw
  let C := bareRow G w
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC9 : C.card = 9 := (bare_row_card w).trans hw9
  have hwC : w ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have haC : a ∈ C ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwa⟩, (mem_inter.mp haS).2⟩
  have hbC : b ∈ C ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hwb⟩, (mem_inter.mp hbS).2⟩
  have hCH2 : (C ∩ H).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hRet : bareContacts G (C \ H) w = 7 := by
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
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor : 52 ≤ effective G C := effective_floor_at_local_nine c.fourFree c.no14 hC hLocal hC9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := C) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter C H
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hwC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    omega
  obtain ⟨I, hI, hStepI⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hI10 : I.card = 10 := by rw [hStepI.size, hC9]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStepI
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStepI
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 6 ≤ bareContacts G (I \ H) w := by omega
  have hIAll : 8 ≤ bareContacts G I w := by omega
  have hChain : EnlargementChain C I 1 := .step hStepI.size hStepI.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  have hINot : ¬ OrdinaryLocal G I := by
    intro hLocal
    by_cases hSmall : (I ∩ H).card ≤ 3
    · exact rank_twelve_no_local_ten_three_highs_six_low_eight_total c hH hAlpha hSpokes
        hwH hI hLocal hI10 hSmall hIRet hIAll
    · have hLost : ((C ∩ H) \ I).card = 0 := by omega
      have hKeep : C ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
      have haI := hKeep haC
      have huI : u ∉ I := by
        intro huI
        have hua := (mem_filter.mp (mem_inter.mp haS).1).2.1
        exact hI huI haI hua.ne hua
      exact rank_twelve_eleven_three_unique_hub_no_a_no_ten_local_ten_impossible c hH hAlpha hSpokes
        huH hu11 hu3 hUnique hNoA hNoTen hI hLocal hI10 huI (by omega) hIRet hIAll
  obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hI hINot
  have hK11 : K.card = 11 := by rw [hStepK.size, hI10]
  have hDrop2 := low_contacts_drop_at_most_one (H := H) w hStepK
  have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) w hStepK
  simp only [sdiff_empty] at hAllDrop2
  have hKRet : 5 ≤ bareContacts G (K \ H) w := by omega
  have hKAll : 7 ≤ bareContacts G K w := by omega
  have hChain2 : EnlargementChain C K 2 := .step hStepI.size hStepI.lost (.step hStepK.size hStepK.lost (.refl K))
  have hKWidth := enlargement_chain_high_count (H := H) hChain2
  by_cases hSmall : (K ∩ H).card ≤ 5
  · exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes
      hwH hK hK11 hSmall hKRet hKAll
  · have hLost : ((C ∩ H) \ K).card = 0 := by omega
    have hKeep : C ∩ H ⊆ K := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
    exact rank_twelve_eleven_three_unique_hub_no_a_two_old_t_eleven_impossible c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hNoTen hw hK hK11 (by omega) hKRet hKAll
      (mem_inter.mpr ⟨hKeep haC, (mem_inter.mp haS).2⟩)
      (mem_inter.mpr ⟨hKeep hbC, (mem_inter.mp hbS).2⟩) hab ha6 hb6

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten_no_external_nine_seven
end Erdos151.Order67
