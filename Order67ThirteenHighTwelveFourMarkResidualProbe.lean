import Order67ThirteenHighTwelveFourMarkOldHighOverlap
import Order67ThirteenHighTwelveFourMarkNineSeven

/-! Probe the third selected nonmark and discharge all selected grade-ten costs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_ten_residual_nine_seven (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (hTop : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hNo6 : ∀ z ∈ H, bareDegree G z = 10 → spokes G H z ≠ 6)
    (e : Endpoint G H I) (hn : e.J.card = 10) (hw : e.width = 4) (hk : e.markCount = 1)
    (hRaw : e.raw = 67) (hd : e.deficit = 4) :
    ∃ p ∈ e.J ∩ H, bareDegree G p = 9 ∧ spokes G H p = 7 := by
  let S := e.J ∩ H
  let B := S.filter (fun v => bareDegree G v = 10)
  let M := e.J ∩ e.marks
  have hTwo : B.card = 2 :=
    (four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNo6 e hn hw hk hRaw hd.le).1
  have hS : S.card = 4 := hw
  have hM : M.card = 1 := hk
  have hSize := card_union_le B M
  have hMiss : ¬ S ⊆ B ∪ M := fun hs => by have hh := card_le_card hs; omega
  obtain ⟨p,hp,hOutside⟩ := not_subset.mp hMiss
  have hNotTen : bareDegree G p ≠ 10 := fun h10 => hOutside (mem_union_left _ (mem_filter.mpr ⟨hp,h10⟩))
  have hNotMark : spokes G H p ≠ 8 := fun h8 => hOutside (mem_union_right _ (mem_inter.mpr
    ⟨(mem_inter.mp hp).1,mem_filter.mpr ⟨(mem_inter.mp hp).2,h8⟩⟩))
  exact ⟨p,hp,(four_marks_ten_grade_row_exact ctx h hGrade hTop hNo6 e hn hw hk hRaw hd.le).2 p hp hNotTen hNotMark⟩

theorem four_marks_ten_residual_tight_probe
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (e : Endpoint G H I) {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67) :
    ∃ p ∈ e.J ∩ H, bareDegree G p = 9 ∧ spokes G H p = 7 ∧
      ∃ f : Endpoint G H (bareRow G p), f.J.card = 12 ∧ f.width = 8 ∧ f.markCount = 4 ∧ p ∉ f.J ∧
        (∀ y ∈ H, bareDegree G y = 10 → y ∉ f.J) ∧ (∀ y ∉ f.J, y ≠ p → f.totalContacts y ≤ 2) := by
  have hM : 4 ≤ (H.filter (fun z => spokes G H z = 8)).card := hm.ge
  have hTop (z : Fin 67) (hz : z ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hM hz).1
  have hNo6 (z : Fin 67) (hz : z ∈ H) (hb : bareDegree G z = 10) : spokes G H z ≠ 6 := by
    have hh := (h.2 z hz).2 hb.ge
    omega
  obtain ⟨p,hp,hp9,hp7⟩ := four_marks_ten_residual_nine_seven ctx h hGrade hTop hNo6 e hn hw hk hRaw hd
  obtain ⟨f,h12,hw8,hk4,hpo,hKeep,hSix⟩ := four_marks_nine_seven_maximum ctx hH hAlpha h hGrade hm
    (mem_inter.mp hp).2 hp9 hp7
  have hNo (y : Fin 67) (hy : y ∈ H) (hb : bareDegree G y = 10) : y ∉ f.J := by
    have hyJ : y ∈ e.J := by
      by_contra ho
      have hh := four_marks_ten_omitted_high_grade_at_most_nine ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw y hy ho
      omega
    obtain ⟨z,hzH,hyz,hpz⟩ := four_marks_ten_selected_nonmark_hits_root_old_high ctx hH h hGrade hTop hNo6
      e huH hu8 huJ hm hn hw hk hr hd hRaw y (mem_inter.mpr ⟨hyJ,hy⟩) hb p hp (by omega)
    have hz := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpz⟩,hzH⟩)
    exact fun hyf => f.independent hyf hz hyz.1.ne hyz.1
  have hEmpty : (f.J ∩ H).filter (fun z => bareDegree G z = 10) = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun z hz => hNo z (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2 (mem_inter.mp (mem_filter.mp hz).1).1)
  have hUpper := (f.raw_with_grade_ten_count ctx (marked_grade h) hTop hGrade).1
  rw [hEmpty,card_empty] at hUpper
  have hFloor : f.floor = 84 := by simp [LocalEndpoint.Endpoint.floor,h12]
  exact ⟨p,hp,hp9,hp7,f,h12,hw8,hk4,hpo,hNo,
    fun y hy hne => raw_root_tight_other_contacts_at_most_two ctx f hpo (by omega) y hy hne⟩

#print axioms four_marks_ten_residual_nine_seven
#print axioms four_marks_ten_residual_tight_probe
end Erdos151.Order67.AfterIsolation
