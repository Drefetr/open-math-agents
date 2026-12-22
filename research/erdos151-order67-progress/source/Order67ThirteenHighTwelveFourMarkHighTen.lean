import Order67ThirteenHighTwelveFourMarkTightContacts

/-! Two bare contacts into a three-set force mutual independence. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem two_bare_contacts_into_three_independent (T U : Finset (Fin 67))
    (hT : T.card = 3) (hN : ∀ y ∈ U, bareContacts G T y = 2) :
    G.IsIndepSet U := by
  intro y hy z hz hyz hAdj
  let A := T.filter (Bare G y)
  let B := T.filter (Bare G z)
  have hA : A.card = 2 := hN y hy
  have hB : B.card = 2 := hN z hz
  have hUnion : (A ∪ B).card ≤ T.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hCard := card_union_add_card_inter A B
  have hNonempty : 0 < (A ∩ B).card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp hNonempty
  have hxA := (mem_filter.mp (mem_inter.mp hx).1).2
  have hxB := (mem_filter.mp (mem_inter.mp hx).2).2
  exact hxA.2 ⟨z,hAdj.symm,hxB.1⟩

#print axioms two_bare_contacts_into_three_independent
end Erdos151.Order67.AfterIsolation

/-! The tight four-mark terminal yields ten independent original highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_exact_high_independent_ten
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67) :
    ∃ K : Finset (Fin 67), K ⊆ H ∧ K.card = 10 ∧ G.IsIndepSet K ∧ e.marks ⊆ K ∧ K = e.marks ∪ ((H \ e.J) \ e.marks) := by
  let S := e.J ∩ H
  let M := e.marks
  let T := S \ M
  let U := (H \ e.J) \ M
  have hSM : S ∩ M = e.J ∩ M := by
    ext x
    simp [S,M,LocalEndpoint.Endpoint.marks,and_assoc]
  have hTcard : T.card = 3 := by
    have hh := card_sdiff_add_card_inter S M
    rw [hSM] at hh
    change T.card + e.markCount = e.width at hh
    omega
  have hOcard : (H \ e.J).card = 9 := by
    have hh := card_sdiff_add_card_inter H e.J
    rw [inter_comm] at hh
    change (H \ e.J).card + e.width = H.card at hh
    omega
  have hOM : (H \ e.J) ∩ M = M \ e.J := by
    ext x
    simp [M,LocalEndpoint.Endpoint.marks,and_assoc,and_comm,and_left_comm]
  have hUcard : U.card = 6 := by
    have hh := card_sdiff_add_card_inter (H \ e.J) M
    have hh2 := card_sdiff_add_card_inter M e.J
    rw [hOM] at hh
    rw [inter_comm] at hh2
    change U.card + (M \ e.J).card = (H \ e.J).card at hh
    change (M \ e.J).card + e.markCount = e.marks.card at hh2
    omega
  have hN (y : Fin 67) (hy : y ∈ U) : bareContacts G T y = 2 := by
    have hyO := mem_sdiff.mp hy
    have hyH := (mem_sdiff.mp hyO.1).1
    have hyJ := (mem_sdiff.mp hyO.1).2
    have hy8 : spokes G H y ≠ 8 := by
      intro hc
      exact hyO.2 (mem_filter.mpr ⟨hyH,hc⟩)
    have hExact := four_marks_ten_omitted_nonmark_exact ctx hH h e huH hu8 huJ hm hn hk hr hd hRaw y hyH hyJ hy8
    have hFilt : T.filter (Bare G y) = S.filter (Bare G y) := by
      ext x
      simp only [T,mem_filter,mem_sdiff]
      constructor
      · rintro ⟨⟨hxS,_⟩,hxy⟩
        exact ⟨hxS,hxy⟩
      · rintro ⟨hxS,hxy⟩
        have hxM : x ∉ M := by
          intro hxM
          have hxH := (mem_inter.mp hxS).2
          have hx8 := (mem_filter.mp hxM).2
          exact (h.1 x hxH hx8).1 y hyH hxy.1.symm
        exact ⟨⟨hxS,hxM⟩,hxy⟩
    change (T.filter (Bare G y)).card = 2
    rw [hFilt]
    exact hExact.1
  have hUind := two_bare_contacts_into_three_independent T U hTcard hN
  have hMsub : M ⊆ H := filter_subset _ _
  have hUsub : U ⊆ H := by
    intro x hx
    exact (mem_sdiff.mp (mem_sdiff.mp hx).1).1
  have hDis : Disjoint M U := disjoint_left.mpr fun x hxM hxU => (mem_sdiff.mp hxU).2 hxM
  have hInd : G.IsIndepSet ((M ∪ U : Finset (Fin 67)) : Set (Fin 67)) := by
    intro x hx y hy hxy hAdj
    rcases mem_union.mp hx with hxM | hxU <;> rcases mem_union.mp hy with hyM | hyU
    · exact (h.1 x (hMsub hxM) (mem_filter.mp hxM).2).1 y (hMsub hyM) hAdj
    · exact (h.1 x (hMsub hxM) (mem_filter.mp hxM).2).1 y (hUsub hyU) hAdj
    · exact (h.1 y (hMsub hyM) (mem_filter.mp hyM).2).1 x (hUsub hxU) hAdj.symm
    · exact hUind hxU hyU hxy hAdj
  refine ⟨M ∪ U,union_subset hMsub hUsub,?_,hInd,subset_union_left,rfl⟩
  rw [card_union_of_disjoint hDis]
  change e.marks.card + U.card = 10
  omega

#print axioms four_marks_ten_exact_high_independent_ten
end Erdos151.Order67.AfterIsolation

/-! All highs omitted by the tight four-mark terminal have bare grade at most nine. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_omitted_high_grade_at_most_nine
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67)
    (z : Fin 67) (hzH : z ∈ H) (hzJ : z ∉ e.J) : bareDegree G z ≤ 9 := by
  by_cases hz8 : spokes G H z = 8
  · have hh := marked_grade h z hzH hz8
    omega
  · have hExact := four_marks_ten_omitted_nonmark_exact ctx hH h e huH hu8 huJ hm hn hk hr hd hRaw z hzH hzJ hz8
    obtain ⟨K,_,_,hKind,_,hK⟩ :=
      four_marks_ten_exact_high_independent_ten ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw
    have hzM : z ∉ e.marks := by
      intro hzM
      exact hz8 (mem_filter.mp hzM).2
    have hzK : z ∈ K := by
      rw [hK]
      exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzJ⟩,hzM⟩)
    have hFilter : H.filter (Bare G z) = (e.J ∩ H).filter (Bare G z) := by
      ext y
      simp only [mem_filter,mem_inter]
      constructor
      · rintro ⟨hyH,hzy⟩
        have hyJ : y ∈ e.J := by
          by_contra hyJ
          have hyK : y ∈ K := by
            rw [hK]
            by_cases hyM : y ∈ e.marks
            · exact mem_union_left _ hyM
            · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,hyJ⟩,hyM⟩)
          exact hKind hzK hyK hzy.1.ne hzy.1
        exact ⟨⟨hyJ,hyH⟩,hzy⟩
      · rintro ⟨⟨_,hyH⟩,hzy⟩
        exact ⟨hyH,hzy⟩
    have hHi : bareContacts G H z = 2 := by
      change (H.filter (Bare G z)).card = 2
      rw [hFilter]
      exact hExact.1
    have hSplit : bareDegree G z = spokes G H z + bareContacts G H z := by
      simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
        (bareContacts_partition (I := univ) (H := H) (G := G) z).symm
    have hCap := ctx.spokesCap z hzH
    omega

#print axioms four_marks_ten_omitted_high_grade_at_most_nine
end Erdos151.Order67.AfterIsolation
