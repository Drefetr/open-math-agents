import Order67ThirteenHighElevenTwoNearTen


/-! The retained-spoke near-nine and near-ten successor chain. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_two_eights_near_nine_not_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 9)
    (ht : (J ∩ H).card ≤ 2) (hr : 7 ≤ bareContacts G (J \ H) u) :
    ¬ OrdinaryLocal G J := by
  intro hLoc
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hEff : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc hn
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  obtain ⟨hCap,_⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  have hHi := sum_le_sum (f := bareDegree G) (s := J ∩ H) (g := fun _ => 10) (fun x hx => hCap x (mem_inter.mp hx).2)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem rank_eleven_two_eights_near_nine_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 9)
    (ht : (J ∩ H).card ≤ 2) (hr : 7 ≤ bareContacts G (J \ H) u) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ OrdinaryEnlargementStep G J K ∧
      K.card = 10 ∧ (K ∩ H).card = 4 ∧ 6 ≤ bareContacts G (K \ H) u := by
  have hNot := rank_eleven_two_eights_near_nine_not_local c hH hAlpha hTwo hu hJ hn ht hr
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNot
  have hK10 : K.card = 10 := by rw [hStep.size,hn]
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hR : 6 ≤ bareContacts G (K \ H) u := by omega
  obtain ⟨_,hh,_⟩ := rank_eleven_two_eights_near_ten_budget c hH hAlpha hTwo hu hK hK10 (by omega) hR
  exact ⟨K,hK,hStep,hK10,hh,hR⟩

#print axioms rank_eleven_two_eights_near_nine_successor
end Erdos151.Order67