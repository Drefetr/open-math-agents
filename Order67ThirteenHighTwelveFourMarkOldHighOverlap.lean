import Order67ThirteenHighTwelveFourMarkHighTen
import Order67ThirteenHighTwelveFourMarkTightGrades

/-! Every selected nonmark high meets the root's old high bare row. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}

theorem four_marks_ten_selected_nonmark_hits_root_old_high
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNoTenSix : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : LocalEndpoint.Endpoint G H I) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67)
    (x : Fin 67) (hx : x ∈ e.J ∩ H) (hx10 : bareDegree G x = 10)
    (y : Fin 67) (hy : y ∈ e.J ∩ H) (hy8 : spokes G H y ≠ 8) :
    ∃ z ∈ H, Bare G x z ∧ Bare G y z := by
  obtain ⟨K,_,hKcard,_,_,hK⟩ :=
    four_marks_ten_exact_high_independent_ten ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw
  let U := (H \ e.J) \ e.marks
  have hDis : Disjoint e.marks U := disjoint_left.mpr fun z hzM hzU => (mem_sdiff.mp hzU).2 hzM
  have hUcard : U.card = 6 := by
    rw [hK,card_union_of_disjoint hDis] at hKcard
    omega
  have hNsub (v : Fin 67) (hv : v ∈ e.J ∩ H) : H.filter (Bare G v) ⊆ U := by
    intro z hz
    obtain ⟨hzH,hvz⟩ := mem_filter.mp hz
    have hzJ : z ∉ e.J := fun hzJ => e.independent (mem_inter.mp hv).1 hzJ hvz.1.ne hvz.1
    have hzM : z ∉ e.marks := by
      intro hzM
      have hz8 := (mem_filter.mp hzM).2
      exact (h.1 z hzH hz8).1 v (mem_inter.mp hv).2 hvz.1.symm
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,hzJ⟩,hzM⟩
  have hSplit (v : Fin 67) : bareDegree G v = spokes G H v + bareContacts G H v := by
    simpa [spokes,ElevenHighThirteen.lows,bareDegree,bareContacts] using
      (bareContacts_partition (I := univ) (H := H) (G := G) v).symm
  have hTens := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNoTenSix e hn hw hk hRaw (by omega)
  have hx5 := hTens.2.2 x (mem_filter.mpr ⟨hx,hx10⟩)
  have hAcard : (H.filter (Bare G x)).card = 5 := by
    have hh := hSplit x
    change bareDegree G x = spokes G H x + (H.filter (Bare G x)).card at hh
    omega
  have hBcard : 2 ≤ (H.filter (Bare G y)).card := by
    by_cases hy10 : bareDegree G y = 10
    · have hy5 := hTens.2.2 y (mem_filter.mpr ⟨hy,hy10⟩)
      have hh := hSplit y
      change bareDegree G y = spokes G H y + (H.filter (Bare G y)).card at hh
      omega
    · have hyRow := (four_marks_ten_grade_row_exact ctx h hGrade hTop hNoTenSix e hn hw hk hRaw (by omega)).2 y hy hy10 hy8
      have hh := hSplit y
      change bareDegree G y = spokes G H y + (H.filter (Bare G y)).card at hh
      omega
  have hUnion := card_le_card (union_subset (hNsub x hx) (hNsub y hy))
  have hCount := card_union_add_card_inter (H.filter (Bare G x)) (H.filter (Bare G y))
  have hPos : 0 < ((H.filter (Bare G x)) ∩ (H.filter (Bare G y))).card := by omega
  obtain ⟨z,hz⟩ := card_pos.mp hPos
  exact ⟨z,(mem_filter.mp (mem_inter.mp hz).1).1,
    (mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩

#print axioms four_marks_ten_selected_nonmark_hits_root_old_high
end Erdos151.Order67.AfterIsolation
