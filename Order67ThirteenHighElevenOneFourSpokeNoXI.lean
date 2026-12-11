import Order67ThirteenHighElevenOneFourSpokeNoIndependentRemainder

/-! A maximum eleven endpoint forces an impossible independent residual class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_four_spoke_no_xi
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) (hJ : G.IsIndepSet J) (hJ11 : J.card = 11)
    (hF6 : (J ∩ H).card = 6) (hpJ : p ∈ J) (hδ : sevenDeficit G H J = 3)
    (hB : 79 ≤ (∑ x ∈ J, bareDegree G x)) : False := by
  let S := H.filter (Bare G p)
  let U := isolates G H
  let W := (H \ insert p U) \ S
  let F := J ∩ H
  obtain ⟨hpU,_,_,hW,_,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change p ∉ U at hpU
  change W.card = spokes G H p at hW
  rw [hp4] at hW
  have hpW : p ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hUD : Disjoint U W := disjoint_left.mpr fun x hx hw =>
    (mem_sdiff.mp (mem_sdiff.mp hw).1).2 (mem_insert_of_mem hx)
  have hF : F = insert p (U ∪ W) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxp : x = p
      · exact mem_insert.mpr (Or.inl hxp)
      · by_cases hxU : x ∈ U
        · exact mem_insert_of_mem (mem_union_left _ hxU)
        · have hxS : x ∉ S := fun h => hJ hpJ hxJ (fun he => hxp he.symm) ((mem_filter.mp h).2.1)
          exact mem_insert_of_mem (mem_union_right _ (mem_sdiff.mpr
            ⟨mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩))
    · rw [card_insert_of_notMem (by simp [hpU,hpW]),card_union_of_disjoint hUD,
        show U.card = 1 from hOne,hW]
      exact hF6.ge
  have hWJ : W ⊆ J := fun x hx => (mem_inter.mp (hF.symm ▸ mem_insert_of_mem (mem_union_right _ hx))).1
  have hInd : G.IsIndepSet W := fun _ hx _ hy => hJ (hWJ hx) (hWJ hy)
  obtain ⟨_,hRest⟩ := rank_eleven_one_eight_four_spoke_remainder c hH hAlpha hOne hp hp11 hp4
  have hSp (x : Fin 67) (hx : x ∈ W) : spokes G H x = 7 := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hxU : x ∉ U := fun h => (mem_sdiff.mp (mem_sdiff.mp hx).1).2 (mem_insert_of_mem h)
    have hc := c.spokesCap x hxH
    have hNot8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hCast : ({p,x} : Finset (Fin 67)) ⊆ F :=
      insert_subset (mem_inter.mpr ⟨hpJ,hp⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hWJ hx,hxH⟩))
    have hDef := sum_le_sum_of_subset_of_nonneg (f := fun z => 7 - spokes G H z)
      hCast (fun _ _ _ => Nat.zero_le _)
    have hpx : p ≠ x := fun h => hpW (h ▸ hx)
    rw [sum_insert (by simpa using hpx),sum_singleton,hp4] at hDef
    change 7 - 4 + (7 - spokes G H x) ≤ sevenDeficit G H J at hDef
    omega
  have hGrade (x : Fin 67) (hx : x ∈ W) : bareDegree G x ≤ 9 := by
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hMax := (hRest x hx).2.2
    by_contra! h
    have h10 : bareDegree G x = 10 := by omega
    have hc := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH h10
    have := hSp x hx
    omega
  have hAll (x : Fin 67) (hx : x ∈ W) : bareDegree G x ≤ 8 := by
    have hg := hGrade x hx
    by_contra! h
    exact rank_eleven_one_eight_four_spoke_independent_remainder c hH hAlpha hOne
      ((mem_sdiff.mp (mem_sdiff.mp hx).1).1) (by omega) (hSp x hx) hp hp11 hp4 hInd hGrade hx
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hHi := sum_le_sum (s := W) (g := fun _ => 8) hAll
  have hU : (∑ x ∈ U, bareDegree G x) = 8 := by
    calc
      _ = ∑ _x ∈ U, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso hx
      _ = _ := by rw [sum_const,smul_eq_mul,show U.card = 1 from hOne]
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ F, bareDegree G x) = _ at hSum
  rw [hF,sum_insert (by simp [hpU,hpW]),hp11,sum_union hUD,hU] at hSum
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo hHi
  rw [hW] at hHi
  have hCard := card_sdiff_add_card_inter J H
  omega

#print axioms rank_eleven_one_eight_four_spoke_no_xi
end Erdos151.Order67
