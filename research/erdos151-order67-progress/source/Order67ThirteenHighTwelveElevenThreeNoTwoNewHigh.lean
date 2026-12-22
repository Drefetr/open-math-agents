import Order67ThirteenHighTwelveElevenThreeTwoHighNoLocalEleven

/-! The two-new-high configuration contradicts a selected (9,7) probe. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_three_no_two_new_high_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hqJ : q ∈ J) (hqH : q ∈ H) (hqB : q ∉ bareRow G u) : False := by
  have hqProfile := rank_twelve_eleven_three_two_high_new_highs_are_nine_seven c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqJ hqH hqB
  let B := bareRow G q
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB9 : B.card = 9 := (bare_row_card q).trans hqProfile.1
  have hqB' : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 2 := by
    have hCut := (bare_row_cut (G := G) (H := H) q).1
    change (B ∩ H).card + spokes G H q = bareDegree G q at hCut
    omega
  have hRet : bareContacts G (B \ H) q = 7 := by
    have he : bareContacts G (B \ H) q = spokes G H q := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B q = 9 := by
    change (B.filter (Bare G q)).card = 9
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB9]
  have hNotLocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hFloor : 52 ≤ effective G B := effective_floor_at_local_nine c.fourFree c.no14 hB hLocal hB9
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := B) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter B H
    have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqB'⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hB
    change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
    omega
  obtain ⟨I, hI, hStepI⟩ := exists_ordinary_enlargement_step hB hNotLocal
  have hI10 : I.card = 10 := by rw [hStepI.size, hB9]
  have hDrop := low_contacts_drop_at_most_one (H := H) q hStepI
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) q hStepI
  simp only [sdiff_empty] at hAllDrop
  have hIRet : 6 ≤ bareContacts G (I \ H) q := by omega
  have hIAll : 8 ≤ bareContacts G I q := by omega
  have hChain : EnlargementChain B I 1 := .step hStepI.size hStepI.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hChain
  have hINot : ¬ OrdinaryLocal G I := by
    intro hLocal
    exact rank_twelve_eleven_three_two_high_no_local_ten_four_highs_six_low c hH hAlpha hSpokes
      huH hu11 hu3 hJ hStep hI hLocal hI10 (by omega) hIRet hIAll
  obtain ⟨K, hK, hStepK⟩ := exists_ordinary_enlargement_step hI hINot
  have hK11 : K.card = 11 := by rw [hStepK.size, hI10]
  have hDrop2 := low_contacts_drop_at_most_one (H := H) q hStepK
  have hAllDrop2 := low_contacts_drop_at_most_one (H := ∅) q hStepK
  simp only [sdiff_empty] at hAllDrop2
  have hKRet : 5 ≤ bareContacts G (K \ H) q := by omega
  have hKAll : 7 ≤ bareContacts G K q := by omega
  have hChain2 : EnlargementChain B K 2 := .step hStepI.size hStepI.lost (.step hStepK.size hStepK.lost (.refl K))
  have hKWidth := enlargement_chain_high_count (H := H) hChain2
  exact rank_twelve_eleven_three_two_high_no_eleven_six_highs_five_low c hH hAlpha hSpokes
    huH hu11 hu3 hJ hStep hqH hK hK11 (by omega) hKRet hKAll

#print axioms rank_twelve_eleven_three_no_two_new_high_successor
end Erdos151.Order67
