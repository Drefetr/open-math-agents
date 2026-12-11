import Order67ThirteenHighElevenMultipleHubThreeFourNoSevenSaturation
/-! The saturated overlap covers the non-hub highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_three_four_no_seven_coverage
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
        (hpq : p ≠ q)
    (hNo7 : ∀ s ∈ (H.filter (Bare G p)).filter (Bare G q), spokes G H s ≠ 7) :
    let S := H.filter (Bare G p)
    let T := H.filter (Bare G q)
    S ∪ T = H \ {p,q} := by
  let S := H.filter (Bare G p)
  let T := H.filter (Bare G q)
  let C := S.filter (Bare G q)
  let M := H.filter (fun x => bareDegree G x = 11)
  obtain ⟨hq4eq,hCeq,_,_⟩ := rank_eleven_two_hubs_three_four_no_seven_overlap_saturation c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hNo7
  change C.card + spokes G H p = 7 at hCeq
  have hSp : S.card + spokes G H p = 11 := by
    have h := (bare_row_cut (G := G) (H := H) p).1
    have he : bareRow G p ∩ H = S := by ext x; simp [bareRow,S,and_comm]
    rw [he,hp11] at h
    exact h
  have hT7 : T.card = 7 := by
    have h := (bare_row_cut (G := G) (H := H) q).1
    have he : bareRow G q ∩ H = T := by ext x; simp [bareRow,T,and_comm]
    rw [he,hq11,hq4eq] at h
    omega
  have hInter : S ∩ T = C := by ext x; simp [S,T,C,and_assoc,and_left_comm,and_comm]
  have hUnionCard : (S ∪ T).card = 11 := by
    have hh := card_union_add_card_inter S T
    rw [hInter,hT7] at hh
    omega
  have hPairM : ({p,q} : Finset (Fin 67)) ⊆ M := by
    simp [insert_subset_iff, M,hpH,hp11,hqH,hq11]
  have hMpair : M = {p,q} := by
    apply (eq_of_subset_of_card_le hPairM ?_).symm
    change M.card ≤ ({p,q} : Finset (Fin 67)).card
    change M.card = 2 at hM2
    simp [hpq,hM2]
  have hUnionSub : S ∪ T ⊆ H \ M := by
    intro x hx
    have hxH : x ∈ H := by
      rcases mem_union.mp hx with hxS | hxT
      · exact (mem_filter.mp hxS).1
      · exact (mem_filter.mp hxT).1
    have hxnot : x ∉ M := by
      intro hxM
      have hx11 := (mem_filter.mp hxM).2
      rcases mem_union.mp hx with hxS | hxT
      · exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hxH hx11 (mem_filter.mp hxS).2
      · exact rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hqH hq11 hxH hx11 (mem_filter.mp hxT).2
    exact mem_sdiff.mpr ⟨hxH,hxnot⟩
  have hRestCard : (H \ M).card = 11 := by
    have hh := card_sdiff_add_card_inter H M
    have hi : H ∩ M = M := inter_eq_right.mpr (filter_subset _ _)
    rw [hi,hH] at hh
    change M.card = 2 at hM2
    omega
  have heq : S ∪ T = H \ M := eq_of_subset_of_card_le hUnionSub (by omega)
  change S ∪ T = H \ {p,q}
  simpa [hMpair] using heq
#print axioms rank_eleven_two_hubs_three_four_no_seven_coverage
end Erdos151.Order67
