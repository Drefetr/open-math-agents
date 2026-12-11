import Order67ThirteenHighElevenMultipleHubCommonAProfile
/-! A shared nine-seven spoke forces at least six common high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_three_four_common_seven_overlap_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q))
    (hs7 : spokes G H s = 7) :
    6 ≤ ((H.filter (Bare G p)).filter (Bare G q)).card := by
  let S := H.filter (Bare G p)
  let T := H.filter (Bare G q)
  let C := S.filter (Bare G q)
  let D := H \ ({p,q} : Finset (Fin 67))
  have hsH := (mem_filter.mp (mem_filter.mp hs).1).1
  have hps := (mem_filter.mp (mem_filter.mp hs).1).2
  have hqs := (mem_filter.mp hs).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  have hs9 := rank_eleven_common_seven_spoke_grade_nine c hH hAlpha hpH hp11 hqH hpq hs hs7
  obtain ⟨J,hJ,_,_,_,hJ4,hpJ,hqJ,_⟩ := rank_eleven_common_nine_seven_local_ten_successor
    c hH hAlpha hsH hs9 hs7 hpH (by omega) hsp hqH hsq hpq
  let R := (J ∩ H) \ ({p,q} : Finset (Fin 67))
  have hpJH : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hpH⟩
  have hqJH : q ∈ J ∩ H := mem_inter.mpr ⟨hqJ,hqH⟩
  have hPairJ : ({p,q} : Finset (Fin 67)) ⊆ J ∩ H := by simp [insert_subset_iff,hpJH,hqJH]
  have hR2 : R.card = 2 := by
    have hh := card_sdiff_add_card_inter (J ∩ H) ({p,q} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairJ,hJ4] at hh
    simp [hpq] at hh
    omega
  have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hqT : q ∉ T := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hpqNo := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11
  have hqS : q ∉ S := fun hx => hpqNo (mem_filter.mp hx).2
  have hpT : p ∉ T := fun hx => hpqNo ⟨(mem_filter.mp hx).2.1.symm, fun ⟨z,hzp,hzq⟩ => (mem_filter.mp hx).2.2 ⟨z,hzq,hzp⟩⟩
  have hUsub : S ∪ T ⊆ D := by
    intro x hx
    rcases mem_union.mp hx with hxS | hxT
    · refine mem_sdiff.mpr ⟨(mem_filter.mp hxS).1,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hpS (he ▸ hxS),fun he => hqS (he ▸ hxS)⟩
    · refine mem_sdiff.mpr ⟨(mem_filter.mp hxT).1,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hpT (he ▸ hxT),fun he => hqT (he ▸ hxT)⟩
  have hD11 : D.card = 11 := by
    have hPairH : ({p,q} : Finset (Fin 67)) ⊆ H := by simp [insert_subset_iff,hpH,hqH]
    have hh := card_sdiff_add_card_inter H ({p,q} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairH,hH] at hh
    simp [hpq] at hh
    omega
  have hRsub : R ⊆ D \ (S ∪ T) := by
    intro x hx
    have hxJH := (mem_sdiff.mp hx).1
    have hxNot := (mem_sdiff.mp hx).2
    have hxJ := (mem_inter.mp hxJH).1
    have hxH := (mem_inter.mp hxJH).2
    have hxp : x ≠ p := by intro he; apply hxNot; simp [he]
    have hxq : x ≠ q := by intro he; apply hxNot; simp [he]
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,hxNot⟩,?_⟩
    intro hxU
    rcases mem_union.mp hxU with hxS | hxT
    · exact hJ hpJ hxJ (Ne.symm hxp) (mem_filter.mp hxS).2.1
    · exact hJ hqJ hxJ (Ne.symm hxq) (mem_filter.mp hxT).2.1
  have hRemain : 2 ≤ (D \ (S ∪ T)).card := by
    have hh := card_le_card hRsub
    omega
  have hUnion9 : (S ∪ T).card ≤ 9 := by
    have hh := card_sdiff_add_card_inter D (S ∪ T)
    rw [inter_eq_right.mpr hUsub,hD11] at hh
    omega
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    have he : bareRow G p ∩ H = S := by ext x; simp [bareRow,S,and_comm]
    rw [he,hp11,hp3] at hh
    omega
  have hT7 : T.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    have he : bareRow G q ∩ H = T := by ext x; simp [bareRow,T,and_comm]
    rw [he,hq11,hq4] at hh
    omega
  have hInter : S ∩ T = C := by ext x; simp [S,T,C,and_assoc,and_left_comm]
  have hUnion := card_union_add_card_inter S T
  rw [hInter,hS8,hT7] at hUnion
  change 6 ≤ C.card
  omega
#print axioms rank_eleven_three_four_common_seven_overlap_six
end Erdos151.Order67
