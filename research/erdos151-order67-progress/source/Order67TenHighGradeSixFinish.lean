import Order67TenHighGradeSixFinishClassification
import Order67TenHighGradeSixRetainedEight

/-! The ten-high, grade-six contradiction at ordinary independence nine. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem retained_five_bare_contacts {C J : Finset (Fin 67)} {u : Fin 67}
    (hC6 : C.card = 6) (hOld : ∀ v ∈ C, Bare G u v) (hLost : (C \ J).card ≤ 1) :
    5 ≤ bareContacts G J u := by
  have hCut := card_sdiff_add_card_inter C J
  have hSub : C ∩ J ⊆ J.filter (Bare G u) := fun v hv =>
    mem_filter.mpr ⟨(mem_inter.mp hv).2, hOld v (mem_inter.mp hv).1⟩
  have hCount := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G J u at hCount
  omega

open Classical in
/-- Every nonbare high pair can be avoided by a maximum nine. -/
theorem Context.six_grade_nonbare_pair_avoidable (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6)
    {u v : Fin 67} (hu : u ∈ H) (hv : v ∈ H) (huv : u ≠ v) (hNonbare : ¬ Bare G u v) :
    ∃ I ⊆ univ \ {u, v}, G.IsIndepSet I ∧ I.card = 9 := by
  by_contra! hNo
  let K : Finset (Fin 67) := univ \ {u, v}
  let C := (univ : Finset (Fin 67)).filter (Bare G u)
  have hC : G.IsIndepSet C := bareNeighbors_independent G univ u
  have hC6 : C.card = 6 := le_antisymm (hGrade u hu) (c.highGrade u hu)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hCK : C ⊆ K := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hBad
    rcases mem_insert.mp hBad with rfl | hBad
    · exact G.irrefl (hOld _ hx).1
    · exact hNonbare ((mem_singleton.mp hBad) ▸ hOld x hx)
  obtain ⟨J, hJ, hJ8, hNew, hLost⟩ :=
    c.six_bare_neighbors_give_retained_eight_of_grade_six hAlpha hGrade hu hC hC6 hOld
  have hJK : J ⊆ K := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hCK hxC
    · have hxL := hNew (mem_sdiff.mpr ⟨hx, hxC⟩)
      refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
      intro hBad
      have hxH : x ∈ H := by
        rcases mem_insert.mp hBad with rfl | hBad
        · exact hu
        · exact (mem_singleton.mp hBad).symm ▸ hv
      exact (mem_sdiff.mp hxL).2 hxH
  have hWidth : (J ∩ H).card ≤ 6 := by
    have hSub : J ∩ H ⊆ C := by
      intro x hx
      obtain ⟨hxJ, hxH⟩ := mem_inter.mp hx
      by_contra hxC
      exact (mem_sdiff.mp (hNew (mem_sdiff.mpr ⟨hxJ, hxC⟩))).2 hxH
    exact (card_le_card hSub).trans_eq hC6
  have hMax (I : Finset (Fin 67)) (hIK : I ⊆ K) (hI : G.IsIndepSet I) : I.card ≤ 8 := by
    have hCap := hI.card_le_indepNum
    by_contra! hBig
    exact hNo I hIK hI (by omega)
  exact c.six_grade_pair_delete_near_eight_impossible hAlpha hGrade huv hJ hJ8 hJK hMax hWidth
    (retained_five_bare_contacts hC6 hOld hLost)

open Classical in
/-- The grade-six branch with ten highs at ordinary independence nine is impossible. -/
theorem Context.nine_impossible_of_bare_grade_le_six (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 6) : False := by
  have hWidth (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) : 7 ≤ (I ∩ H).card :=
    c.nine_width_at_least_seven_of_grade_six hAlpha hGrade hI hI9
  obtain ⟨p, hp, hStar⟩ := c.six_grade_high_erase_independent hWidth
    (fun u hu v hv huv hNonbare => c.six_grade_nonbare_pair_avoidable hAlpha hGrade hu hv huv hNonbare)
  have hOutside : (H.erase p).card = 9 := by rw [card_erase_of_mem hp, c.ten]
  obtain ⟨u, huE, hpU⟩ : ∃ u ∈ H.erase p, ¬ Bare G p u := by
    by_contra! hAll
    have hSub : H.erase p ⊆ univ.filter (Bare G p) :=
      fun v hv => mem_filter.mpr ⟨mem_univ _, hAll v hv⟩
    have h := card_le_card hSub
    change (H.erase p).card ≤ bareDegree G p at h
    have hCap := hGrade p hp
    omega
  have hu := mem_of_mem_erase huE
  let C := (univ : Finset (Fin 67)).filter (Bare G u)
  let W := (H.erase p).erase u
  have hC : G.IsIndepSet C := bareNeighbors_independent G univ u
  have hC6 : C.card = 6 := le_antisymm (hGrade u hu) (c.highGrade u hu)
  have hOld (x : Fin 67) (hx : x ∈ C) : Bare G u x := (mem_filter.mp hx).2
  have hCL : C ⊆ lows H := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _, ?_⟩
    intro hxH
    have hBare := hOld x hx
    by_cases h : x = p
    · subst x
      exact hpU ⟨hBare.1.symm, fun ⟨y, hyp, hyu⟩ => hBare.2 ⟨y, hyu, hyp⟩⟩
    · exact hStar huE (mem_erase.mpr ⟨h, hxH⟩) hBare.1.ne hBare.1
  have hWE : W ⊆ H.erase p := erase_subset _ _
  have hWH : W ⊆ H := hWE.trans (erase_subset _ _)
  have huW : u ∉ W := notMem_erase _ _
  have hW : G.IsIndepSet W := hStar.mono (coe_subset.mpr hWE)
  have hW8 : W.card = 8 := by rw [card_erase_of_mem huE, hOutside]
  have hMax (T : Finset (Fin 67)) (hTW : T ⊆ W) (hT3 : T.card = 3)
      (I : Finset (Fin 67)) (hIK : I ⊆ univ \ insert u T) (hI : G.IsIndepSet I) : I.card ≤ 8 := by
    have hDel : insert u T ⊆ H := insert_subset hu (hTW.trans hWH)
    have hDel4 : (insert u T).card = 4 := by rw [card_insert_of_notMem (fun h => huW (hTW h)), hT3]
    have hRem : (H \ insert u T).card = 6 := by
      have h := card_sdiff_add_card_eq_card hDel
      rw [hDel4, c.ten] at h
      omega
    have hSub : I ∩ H ⊆ H \ insert u T := fun x hx =>
      mem_sdiff.mpr ⟨(mem_inter.mp hx).2, (mem_sdiff.mp (hIK (mem_inter.mp hx).1)).2⟩
    have hCount := (card_le_card hSub).trans_eq hRem
    have hCap := hI.card_le_indepNum
    by_contra! hBig
    have hI9 : I.card = 9 := by omega
    have := hWidth I hI hI9
    omega
  obtain ⟨J, hJ, hJ8, hNew, hLost⟩ :=
    c.six_bare_neighbors_give_retained_eight_of_grade_six hAlpha hGrade hu hC hC6 hOld
  have hJL : J ⊆ lows H := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact hCL hxC
    · exact hNew (mem_sdiff.mpr ⟨hx, hxC⟩)
  have hKeep : 5 ≤ ordinaryContacts G J u := by
    have hSub : J.filter (Bare G u) ⊆ J.filter (G.Adj u) := fun x hx =>
      mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩
    exact (retained_five_bare_contacts hC6 hOld hLost).trans (card_le_card hSub)
  exact c.six_grade_independent_deletions_near_low_eight_impossible hAlpha hGrade hu hWH huW hW
    (m := 3) (by omega) hMax hJ hJ8 hJL hKeep

#print axioms Context.nine_impossible_of_bare_grade_le_six

end
end Erdos151.Order67.TenHighThirteen
