import Order67ThirteenHighElevenOneNearTerminal
import Order67AtMostFiveHighCommon

/-! Independent holder sets around a low eight-spoke neighborhood. -/

namespace Erdos151.Order67
open Finset SimpleGraph
open AtMostFiveHigh (enlargesIn ordinaryContacts fiber fiber_private fiber_contact fiber_card_le_two)
open ElevenHighThirteen (lows spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_eleven_one_eight_holder_geometry
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5) :
    let C := (lows H).filter (Bare G u)
    (¬ enlargesIn G C (lows H)) ∧
    (∀ v ∈ H, ∀ J ⊆ lows H, G.IsIndepSet J → J.card = 8 →
      7 ≤ (C ∩ J).card → 0 < ordinaryContacts G J v) ∧
    (∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False) := by
  intro C
  have hC8 : C.card = 8 := (mem_filter.mp hu).2
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := by
    intro a ha b hb _ hab
    exact (mem_filter.mp ha).2.2 ⟨b,(mem_filter.mp hb).2.1.symm,hab.symm⟩
  have hRetention (I : Finset (Fin 67)) : (C ∩ I).card ≤ bareContacts G (I \ H) u := by
    apply card_le_card
    intro x hx
    obtain ⟨hxC,hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,(mem_sdiff.mp (hCL hxC)).2⟩,(mem_filter.mp hxC).2⟩
  refine ⟨?_,?_,?_⟩
  · rintro ⟨J,hJL,hJ,hSize,hLost⟩
    have hPart := card_sdiff_add_card_inter C J
    have hEmpty := AtMostFiveHigh.low_inter_empty hJL
    have hJ9 : J.card = 9 := by omega
    have hJh : (J ∩ H).card = 0 := by rw [hEmpty,card_empty]
    exact rank_eleven_one_eight_no_narrow_near_start c hH hAlpha hOne hu hGrade hSp hJ
      (by omega) (by omega) (by have := hRetention J; omega)
  · intro v hv J hJL hJ hJ8 hKeep
    by_contra! hZero
    have hNo (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := fun ha => by
      have hh : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,ha⟩⟩
      omega
    let I := insert v J
    have hvJ : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
    have hI : G.IsIndepSet I := indep_insert_of_misses hJ hNo
    have hI9 : I.card = 9 := by rw [card_insert_of_notMem hvJ,hJ8]
    have hIH : I ∩ H ⊆ {v} := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxI with h | h
      · exact mem_singleton.mpr h
      · exact False.elim ((mem_sdiff.mp (hJL h)).2 hxH)
    have hI1 := card_le_card hIH
    rw [card_singleton] at hI1
    have hKeepI := card_le_card (show C ∩ J ⊆ C ∩ I from fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_insert_of_mem (mem_inter.mp hx).2⟩)
    have hr : 7 ≤ bareContacts G (I \ H) u := by have := hRetention I; omega
    exact rank_eleven_one_eight_no_narrow_near_start c hH hAlpha hOne hu hGrade hSp hI
      (by omega) (by omega) (by omega)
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
    exact rank_eleven_one_eight_no_narrow_near_start c hH hAlpha hOne hu hGrade hSp hI
      (by omega) (by omega) (by have := hRetention I; omega)

#print axioms rank_eleven_one_eight_holder_geometry
end Erdos151.Order67