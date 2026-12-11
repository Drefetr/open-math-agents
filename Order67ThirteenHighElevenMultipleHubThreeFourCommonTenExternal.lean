import Order67ThirteenHighElevenMultipleHubThreeFourNoCommonD
/-! A common grade-ten high sees every high outside both hub neighborhoods. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_three_four_common_ten_sees_external
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q))
    (hs10 : bareDegree G s = 10) (hs5 : spokes G H s ≤ 5)
    (hxH : x ∈ H) (hxp : x ≠ p) (hxq : x ≠ q)
    (hxS : x ∉ H.filter (Bare G p)) (hxT : x ∉ H.filter (Bare G q)) : Bare G s x := by
  let S := H.filter (Bare G p)
  let T := H.filter (Bare G q)
  let C := S.filter (Bare G q)
  let D := H \ ({p,q} : Finset (Fin 67))
  let U := D \ (S ∪ T)
  let Z := (H.filter (Bare G s)) \ ({p,q} : Finset (Fin 67))
  have hsS := (mem_filter.mp hs).1
  have hqs := (mem_filter.mp hs).2
  have hps := (mem_filter.mp hsS).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  have hpS : p ∉ S := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hqT : q ∉ T := fun hx => (mem_filter.mp hx).2.1.ne rfl
  have hpqNo := rank_eleven_grade_eleven_highs_not_bare_adjacent c hH hAlpha hpH hp11 hqH hq11
  have hqS : q ∉ S := fun hx => hpqNo (mem_filter.mp hx).2
  have hpT : p ∉ T := fun hx => hpqNo ⟨(mem_filter.mp hx).2.1.symm, fun ⟨z,hzp,hzq⟩ => (mem_filter.mp hx).2.2 ⟨z,hzq,hzp⟩⟩
  have hUsub : S ∪ T ⊆ D := by
    intro y hy
    rcases mem_union.mp hy with hyS | hyT
    · refine mem_sdiff.mpr ⟨(mem_filter.mp hyS).1,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hpS (he ▸ hyS),fun he => hqS (he ▸ hyS)⟩
    · refine mem_sdiff.mpr ⟨(mem_filter.mp hyT).1,?_⟩
      simp only [mem_insert,mem_singleton,not_or]
      exact ⟨fun he => hpT (he ▸ hyT),fun he => hqT (he ▸ hyT)⟩
  have hD11 : D.card = 11 := by
    have hPairH : ({p,q} : Finset (Fin 67)) ⊆ H := by simp [insert_subset_iff,hpH,hqH]
    have hh := card_sdiff_add_card_inter H ({p,q} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairH,hH] at hh
    simp [hpq] at hh
    omega
  have hS8 : S.card = 8 := by
    have hh := (bare_row_cut (G := G) (H := H) p).1
    have he : bareRow G p ∩ H = S := by ext y; simp [bareRow,S,and_comm]
    rw [he,hp11,hp3] at hh
    omega
  have hT7 : T.card = 7 := by
    have hh := (bare_row_cut (G := G) (H := H) q).1
    have he : bareRow G q ∩ H = T := by ext y; simp [bareRow,T,and_comm]
    rw [he,hq11,hq4] at hh
    omega
  have hInter : S ∩ T = C := by ext y; simp [S,T,C,and_assoc,and_left_comm]
  have hC7 : C.card ≤ 7 := by
    have hCT : C ⊆ T := by
      intro y hy
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,(mem_filter.mp hy).2⟩
    have hh := card_le_card hCT
    omega
  have hUnion8 : 8 ≤ (S ∪ T).card := by
    have hh := card_union_add_card_inter S T
    rw [hInter,hS8,hT7] at hh
    omega
  have hU3 : U.card ≤ 3 := by
    have hh := card_sdiff_add_card_inter D (S ∪ T)
    rw [inter_eq_right.mpr hUsub,hD11] at hh
    change U.card + (S ∪ T).card = 11 at hh
    omega
  have hZsub : Z ⊆ U := by
    intro y hy
    have hyZ := (mem_sdiff.mp hy).1
    have hynot := (mem_sdiff.mp hy).2
    have hyH := (mem_filter.mp hyZ).1
    have hsy := (mem_filter.mp hyZ).2
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hynot⟩,?_⟩
    intro hyUnion
    rcases mem_union.mp hyUnion with hyS | hyT
    · exact hsp.2 ⟨y,hsy.1.symm,(mem_filter.mp hyS).2.1.symm⟩
    · exact hsq.2 ⟨y,hsy.1.symm,(mem_filter.mp hyT).2.1.symm⟩
  have hPairZ : ({p,q} : Finset (Fin 67)) ⊆ H.filter (Bare G s) := by
    have hpZ : p ∈ H.filter (Bare G s) := mem_filter.mpr ⟨hpH,hsp⟩
    have hqZ : q ∈ H.filter (Bare G s) := mem_filter.mpr ⟨hqH,hsq⟩
    simp [insert_subset_iff,hpZ,hqZ]
  have hZ3 : 3 ≤ Z.card := by
    have hh := card_sdiff_add_card_inter (H.filter (Bare G s)) ({p,q} : Finset (Fin 67))
    rw [inter_eq_right.mpr hPairZ] at hh
    simp [hpq] at hh
    change Z.card + 2 = (H.filter (Bare G s)).card at hh
    have hCut := (bare_row_cut (G := G) (H := H) s).1
    have he : bareRow G s ∩ H = H.filter (Bare G s) := by ext y; simp [bareRow,and_comm]
    rw [he,hs10] at hCut
    omega
  have hZU : Z = U := eq_of_subset_of_card_le hZsub (by omega)
  change x ∉ S at hxS
  change x ∉ T at hxT
  have hxU : x ∈ U := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,?_⟩,?_⟩
    · simp [hxp,hxq]
    · simp [hxS,hxT]
  have hxZ : x ∈ Z := by rw [hZU]; exact hxU
  exact (mem_filter.mp (mem_sdiff.mp hxZ).1).2
#print axioms rank_eleven_three_four_common_ten_sees_external
end Erdos151.Order67
