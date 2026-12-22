import Order67ThirteenHighElevenThreeNearTen
import Order67ThirteenHighElevenThreeNearEleven

/-! The retained-spoke near-nine and near-ten successor chain. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_three_eights_near_nine_not_local
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (hu : u ∈ isolates G H)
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
  have hHi := sum_le_sum (f := bareDegree G) (s := J ∩ H) (g := fun _ => 10) (fun x hx => by
    have hh := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hNot := rank_eleven_three_eights_no_bare_degree_eleven c hH hAlpha hThree (mem_inter.mp hx).2
    omega)
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHi hLo
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hCards := card_sdiff_add_card_inter J H
  omega

open Classical in
theorem rank_eleven_three_eights_near_ten_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hr : 6 ≤ bareContacts G (J \ H) u) :
    ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ EnlargementChain J K 1 ∧
      (K ∩ H).card = 6 ∧ ∀ x ∈ K ∩ H, ∀ y, G.Adj x y → Bare G x y := by
  have hNot := rank_eleven_three_eights_near_ten_not_local c hH hAlpha hThree hu hJ hn ht hr
  obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNot
  have hK11 : K.card = 11 := by rw [hStep.size,hn]
  have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hWidth := enlargement_chain_high_count (H := H) hChain
  obtain ⟨h6,_,hPure⟩ := rank_eleven_three_eights_near_eleven_pure
    c hH hAlpha hThree hu hK hK11 (by omega) (by omega)
  exact ⟨K,hK,hChain,h6,hPure⟩

open Classical in
theorem rank_eleven_three_eights_near_nine_successor
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hThree : (isolates G H).card = 3) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 9)
    (ht : (J ∩ H).card ≤ 2) (hr : 7 ≤ bareContacts G (J \ H) u) :
    ∃ K : Finset (Fin 67), EnlargementChain J K 2 ∧
      (K ∩ H).card = 6 ∧ ∀ x ∈ K ∩ H, ∀ y, G.Adj x y → Bare G x y := by
  have hNot := rank_eleven_three_eights_near_nine_not_local c hH hAlpha hThree hu hJ hn ht hr
  obtain ⟨I,hI,hStep⟩ := exists_ordinary_enlargement_step hJ hNot
  have hI10 : I.card = 10 := by rw [hStep.size,hn]
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
  have hWidth := enlargement_chain_high_count (H := H) hChain
  obtain ⟨K,_,hIK,h6,hPure⟩ := rank_eleven_three_eights_near_ten_successor
    c hH hAlpha hThree hu hI hI10 (by omega) (by omega)
  exact ⟨K,.step hStep.size hStep.lost hIK,h6,hPure⟩

#print axioms rank_eleven_three_eights_near_nine_successor
#print axioms rank_eleven_three_eights_near_ten_successor
end Erdos151.Order67
