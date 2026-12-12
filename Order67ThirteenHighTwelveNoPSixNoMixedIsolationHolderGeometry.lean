import Order67ThirteenHighTwelveNoPSixNoMixedIsolationNearPurity

/-! Independent holder sets around a low eight-spoke neighborhood. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn ordinaryContacts fiber fiber_private fiber_contact fiber_card_le_two)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_isolated_holder_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) :
    let C := (lows H).filter (Bare G u)
    (¬ enlargesIn G C (lows H)) ∧
    (∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v) ∧
    (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) ∧
    (∀ a ∈ C, ∀ v ∈ fiber G C H a, ∀ w ∈ fiber G C H a,
      v ≠ w → ¬ G.Adj v w → PureAt G v ∨ PureAt G w) := by
  intro C
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  have hRetention (I : Finset (Fin 67)) : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,(mem_sdiff.mp (hCL hxC)).2⟩,(mem_filter.mp hxC).2⟩
  refine ⟨?_,?_,?_,?_⟩
  · rintro ⟨J,hJL,hJ,hSize,hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := AtMostFiveHigh.low_inter_empty hJL
    obtain ⟨K,_,_,_,h12,h8,_,hWidth,_,_,_,_⟩ :=
      rank_twelve_no_p_six_isolated_near_terminal ctx hH hAlpha hP hCount hIso hGrade
        hu hu8 hJ (by omega) (by rw [hEmpty,card_empty]; omega) (by have := hRetention J; omega)
    rw [hEmpty,card_empty] at hWidth
    omega
  · intro v hv J hJL hJ hJ8 hKeep
    have hR : 7 ≤ bareContacts G J u := by
      have hEq : J \ H = J := sdiff_eq_left.mpr
        (disjoint_left.mpr fun x hx hxH => (mem_sdiff.mp (hJL hx)).2 hxH)
      have h := hRetention J
      rw [hEq] at h
      exact hKeep.trans h
    obtain ⟨x,hx,hvx⟩ := rank_twelve_no_p_six_isolated_low_eight_meets_high ctx hH hAlpha hP hCount hIso hGrade hu hu8 hv hJ hJ8 (fun x hx => (mem_sdiff.mp (hJL hx)).2) hR
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hvx⟩⟩
  · intro a ha T hT hT3 hTI
    let I := C.erase a ∪ T
    have hTH : T ⊆ H := hT.trans (filter_subset _ _)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 (hTH hy)
    have hPriv (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) : ¬ G.Adj x y := by
      have hxOut : x ∉ C := fun hh => (mem_sdiff.mp (hCL hh)).2 (hTH hx)
      exact (fiber_private (hT hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => hPriv y hy x hx h.symm
      · exact hPriv x hx y hy
      · exact hTI hx hy hne
    have hSize : I.card = 10 := by
      change (C.erase a ∪ T).card = 10
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8,hT3]
    have hWidth : (I ∩ H).card ≤ 3 := by
      rw [← hT3]
      apply card_le_card
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_union.mp hxI with hx | hx
      · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
      · exact hx
    have hKeep := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
    rw [card_erase_of_mem ha,hC8] at hKeep
    obtain ⟨J,_,_,_,h12,h8,_,hGain,_,_,_,_⟩ :=
      rank_twelve_no_p_six_isolated_near_terminal ctx hH hAlpha hP hCount hIso hGrade
        hu hu8 hI (by omega) (by omega) (by have := hRetention I; omega)
    omega
  · intro a ha v hv w hw hvw hNot
    let T : Finset (Fin 67) := {v,w}
    let I := C.erase a ∪ T
    have hTF : T ⊆ fiber G C H a := insert_subset hv (singleton_subset_iff.mpr hw)
    have hTH : T ⊆ H := hTF.trans (filter_subset _ _)
    have hTI : G.IsIndepSet T := indep_insert_of_misses
      (by simp : G.IsIndepSet ({w} : Finset (Fin 67))) (fun y hy => by rw [mem_singleton.mp hy]; exact hNot)
    have hDis : Disjoint (C.erase a) T := disjoint_left.mpr fun x hx hy =>
      (mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 (hTH hy)
    have hPriv (x : Fin 67) (hx : x ∈ T) (y : Fin 67) (hy : y ∈ C.erase a) : ¬ G.Adj x y := by
      have hxOut : x ∉ C := fun hh => (mem_sdiff.mp (hCL hh)).2 (hTH hx)
      exact (fiber_private (hTF hx) hxOut).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy)
    have hI : G.IsIndepSet I := by
      intro x hx y hy hne
      rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
      · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hne
      · exact fun h => hPriv y hy x hx h.symm
      · exact hPriv x hx y hy
      · exact hTI hx hy hne
    have hSize : I.card = 9 := by
      change (C.erase a ∪ T).card = 9
      rw [card_union_of_disjoint hDis,card_erase_of_mem ha,hC8,show T.card = 2 from card_pair hvw]
    have hEq : I ∩ H = T := by
      apply Subset.antisymm
      · intro x hx
        obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
        rcases mem_union.mp hxI with hx | hx
        · exact False.elim ((mem_sdiff.mp (hCL (mem_of_mem_erase hx))).2 hxH)
        · exact hx
      · exact fun x hx => mem_inter.mpr ⟨mem_union_right _ hx,hTH hx⟩
    have hKeep := card_le_card (show C.erase a ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨mem_of_mem_erase hx,mem_union_left _ hx⟩)
    rw [card_erase_of_mem ha,hC8] at hKeep
    have hImpure := rank_twelve_no_p_six_isolated_near_nine_at_most_one_impure ctx hH hAlpha hP hCount hIso hGrade hu hu8 hI hSize (by rw [hEq]; exact (card_pair hvw).le)
      (by have := hRetention I; omega)
    by_contra! hn
    have hBad (x : Fin 67) (hx : ¬ PureAt G x) : ∃ y, G.Adj x y ∧ ¬ Bare G x y := by
      unfold PureAt at hx
      push Not at hx
      obtain ⟨y,hy,hb⟩ := hx
      exact ⟨y,hy,hb⟩
    have hSub : T ⊆ (I ∩ H).filter (fun x => ∃ y, G.Adj x y ∧ ¬ Bare G x y) := by
      intro x hx
      refine mem_filter.mpr ⟨hEq.symm ▸ hx,?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact hBad _ hn.1
      · obtain rfl := mem_singleton.mp hx
        exact hBad _ hn.2
    exact (by decide : ¬ (2 ≤ (1 : ℕ))) ((card_pair hvw).symm ▸ (card_le_card hSub).trans hImpure)

#print axioms rank_twelve_no_p_six_isolated_holder_geometry
end Erdos151.Order67.ThirteenHighThirteen
