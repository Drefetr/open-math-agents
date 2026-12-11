import Order67ThirteenHighElevenZeroTenSixSaturated
import Order67HighTerminalsTwoPeers

/-! The saturated successor contradiction excludes the (10,6) type once grade eleven is absent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_zero_eights_no_ten_six_of_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6) : False := by
  let U := isolates G H
  let A := H.filter fun x => bareDegree G x = 9 ∧ spokes G H x = 7
  let P := H.filter fun x => bareDegree G x = 10 ∧ spokes G H x = 6
  have hAP : Disjoint A P := disjoint_left.mpr fun x hx hy => by
    have h9 := (mem_filter.mp hx).2.1
    have h10 := (mem_filter.mp hy).2.1
    omega
  have hOutside (x : Fin 67) (hx : x ∈ A ∪ P) : x ∈ H \ U := by
    have hxH : x ∈ H := (mem_union.mp hx).elim (fun h => (mem_filter.mp h).1) (fun h => (mem_filter.mp h).1)
    refine mem_sdiff.mpr ⟨hxH,fun hxU => ?_⟩
    have h8 := (mem_filter.mp hxU).2
    rcases mem_union.mp hx with h | h
    · have h7 := (mem_filter.mp h).2.2
      omega
    · have h6 := (mem_filter.mp h).2.2
      omega
  let hNext := fun (p : Fin 67) (hp : p ∈ P) =>
    rank_eleven_zero_eights_ten_six_saturated_successor c hH hAlpha hZero hGrade
      (mem_filter.mp hp).1 (mem_filter.mp hp).2.1 (mem_filter.mp hp).2.2
  have hN (x : Fin 67) (hx : x ∈ P) : H.filter (Bare G x) = (A ∪ P).filter (Bare G x) := by
    obtain ⟨J,_,_,_,_,_,ht,hKeep,_⟩ := hNext x hx
    apply Subset.antisymm _ (filter_subset_filter _ fun y hy => (mem_sdiff.mp (hOutside y hy)).1)
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    have hyJ := hKeep hy
    have hyU : y ∉ U := fun h => by
      change y ∈ isolates G H at h
      rw [card_eq_zero.mp hZero] at h
      exact notMem_empty _ h
    have hyT := ht y (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ,hyH⟩,hyU⟩)
    exact mem_filter.mpr ⟨hyT.elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hyH,h⟩))
      (fun h => mem_union_right _ (mem_filter.mpr ⟨hyH,h⟩)),hxy⟩
  have hA (x : Fin 67) (hx : x ∈ A) : ((A ∪ P).filter (Bare G x)).card ≤ 2 := by
    obtain ⟨hxH,hx9,hx7⟩ := mem_filter.mp hx
    have hSub : A ∪ P ⊆ H := fun y hy => (mem_sdiff.mp (hOutside y hy)).1
    have hh := card_le_card (filter_subset_filter (Bare G x) hSub)
    obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hRow,hx9,hx7] at hCut
    change bareContacts G H x + 7 = 9 at hCut
    change _ ≤ bareContacts G H x at hh
    omega
  have hP (x : Fin 67) (hx : x ∈ P) : ((A ∪ P).filter (Bare G x)).card = 4 := by
    obtain ⟨_,hx10,hx6⟩ := mem_filter.mp hx
    obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
    rw [hRow,hx10,hx6] at hCut
    unfold bareContacts at hCut
    rw [hN x hx] at hCut
    omega
  have hSize : (A ∪ P).card ≤ 13 := (card_le_card (fun x hx => (mem_sdiff.mp (hOutside x hx)).1)).trans_eq hH
  have hEmpty : P = ∅ := by
    apply no_four_spoke_highs_with_two_peer_successors hSize hAP hA hP
    intro p hp
    obtain ⟨J,hJ,hpJ,hJ6,hJU0,hP2,hT,hKeep,hOmitted⟩ := hNext p hp
    let S := (J ∩ H) \ U
    have hS : S ⊆ A ∪ P := by
      intro x hx
      have hxH := (mem_inter.mp (mem_sdiff.mp hx).1).2
      exact (hT x hx).elim (fun h => mem_union_left _ (mem_filter.mpr ⟨hxH,h⟩))
        (fun h => mem_union_right _ (mem_filter.mpr ⟨hxH,h⟩))
    have hS6 : S.card = 6 := by
      have he : (J ∩ H) ∩ U = J ∩ U := by
        ext x
        simp only [U,mem_inter]
        exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
      have hh := card_sdiff_add_card_inter (J ∩ H) U
      rw [he,hJ6,show (J ∩ U).card = 0 from hJU0] at hh
      change S.card + 0 = 6 at hh
      omega
    have hSP : S ∩ P = (J ∩ H).filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 6) := by
      ext x
      constructor
      · intro h
        exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_filter.mp (mem_inter.mp h).2).2⟩
      · intro h
        obtain ⟨hxF,hType⟩ := mem_filter.mp h
        have hxP : x ∈ P := mem_filter.mpr ⟨(mem_inter.mp hxF).2,hType⟩
        have hxU := (mem_sdiff.mp (hOutside x (mem_union_right _ hxP))).2
        exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨hxF,hxU⟩,hxP⟩
    have hSA : (S ∩ A).card = 4 := by
      have he : (S ∩ A) ∪ (S ∩ P) = S := by
        ext x
        simp only [mem_union,mem_inter]
        exact ⟨fun h => h.elim And.left And.left, fun h => (mem_union.mp (hS h)).elim
          (fun ha => Or.inl ⟨h,ha⟩) (fun hp => Or.inr ⟨h,hp⟩)⟩
      have hh := card_union_of_disjoint (hAP.mono (inter_subset_right : S ∩ A ⊆ A)
        (inter_subset_right : S ∩ P ⊆ P))
      rw [he,hS6,hSP,hP2] at hh
      omega
    refine ⟨S,hS,hSA,by rw [hSP,hP2],fun h => hpJ (mem_inter.mp (mem_sdiff.mp h).1).1,?_,?_,?_⟩
    · intro x hx y hy hb
      exact hJ (mem_inter.mp (mem_sdiff.mp hx).1).1 (mem_inter.mp (mem_sdiff.mp hy).1).1 hb.1.ne hb.1
    · intro q hq hpq
      obtain ⟨hqH,hqU⟩ := mem_sdiff.mp (hOutside q hq)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep (mem_filter.mpr ⟨hqH,hpq⟩),hqH⟩,hqU⟩
    · intro q hq hqS hqp
      have hqX := hOutside q hq
      have hqJ : q ∉ J := fun h => hqS (mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨h,(mem_sdiff.mp hqX).1⟩,(mem_sdiff.mp hqX).2⟩)
      exact hOmitted q (mem_erase.mpr ⟨hqp,mem_sdiff.mpr ⟨hqX,hqJ⟩⟩)
  have hMem : u ∈ P := mem_filter.mpr ⟨hu,hu10,hu6⟩
  rw [hEmpty] at hMem
  exact notMem_empty _ hMem

#print axioms rank_eleven_zero_eights_no_ten_six_of_grade_cap
end Erdos151.Order67
