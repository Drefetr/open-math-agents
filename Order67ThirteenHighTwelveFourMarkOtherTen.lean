import Order67ThirteenHighTwelveFourMarkRowSuccessors
import Order67ThirteenHighTwelveFourMarksGrade

/-! The second grade-ten high overfills an omitted column of an order-eleven successor. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {x y : Fin 67}

theorem four_marks_two_tens_share_four (h : Conclusion G H) (hH : H.card = 13)
    (e : Endpoint G H I) (hm : e.marks.card = 4) (hw : e.width = 4) (hk : e.markCount = 1)
    (hx : x ∈ e.J ∩ H) (hy : y ∈ e.J ∩ H) (hx10 : bareDegree G x = 10) (hy10 : bareDegree G y = 10)
    (hx5 : spokes G H x = 5) (hy5 : spokes G H y = 5) :
    4 ≤ ((H.filter (Bare G x)) ∩ (H.filter (Bare G y))).card := by
  let P := (e.J ∩ H) ∪ e.marks
  have hBoth : (e.J ∩ H) ∩ e.marks = e.J ∩ e.marks := by
    ext z
    simp [LocalEndpoint.Endpoint.marks,and_assoc]
  have hPcard := card_union_add_card_inter (e.J ∩ H) e.marks
  rw [hBoth] at hPcard
  change P.card + e.markCount = e.width + e.marks.card at hPcard
  have hPH : P ⊆ H := union_subset inter_subset_right (filter_subset _ _)
  have hRemain := card_sdiff_add_card_inter H P
  rw [inter_eq_right.mpr hPH] at hRemain
  have hSub (v : Fin 67) (hv : v ∈ e.J ∩ H) : H.filter (Bare G v) ⊆ H \ P := by
    intro z hz
    obtain ⟨hzH,hvz⟩ := mem_filter.mp hz
    refine mem_sdiff.mpr ⟨hzH,?_⟩
    intro hzP
    rcases mem_union.mp hzP with hzJ | hzM
    · exact e.independent (mem_inter.mp hv).1 (mem_inter.mp hzJ).1 hvz.1.ne hvz.1
    · exact (h.1 z hzH (mem_filter.mp hzM).2).1 v (mem_inter.mp hv).2 hvz.1.symm
  have hFive (v : Fin 67) (hb : bareDegree G v = 10) (hc : spokes G H v = 5) :
      (H.filter (Bare G v)).card = 5 := by
    obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) v
    rw [hEq,hb,hc] at hCut
    change (H.filter (Bare G v)).card + 5 = 10 at hCut
    omega
  have hUnion := card_le_card (union_subset (hSub x hx) (hSub y hy))
  have hInt := card_union_add_card_inter (H.filter (Bare G x)) (H.filter (Bare G y))
  rw [hFive x hx10 hx5,hFive y hy10 hy5] at hInt
  omega

theorem four_marks_grade_ten_eleven_other_ten_impossible
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (h : Conclusion G H)
    (e : Endpoint G H I) (hm : e.marks.card = 4) (hw : e.width = 4) (hk : e.markCount = 1)
    (hx : x ∈ e.J ∩ H) (hy : y ∈ e.J ∩ H) (hyx : y ≠ x)
    (hx10 : bareDegree G x = 10) (hy10 : bareDegree G y = 10) (hx5 : spokes G H x = 5) (hy5 : spokes G H y = 5)
    (hOld : ∀ z ∈ H, Bare G x z → bareDegree G z ≤ 9)
    (f : Endpoint G H (bareRow G x)) (hf : f.J.card = 11) (hf2 : f.markCount = 2) : False := by
  obtain ⟨_,_,hLow,hContact,hRaw,_,hKeep⟩ := four_marks_grade_ten_eleven_saturation ctx h
    (mem_inter.mp hx).2 hx10 hx5 hOld f hf hf2
  have hSub : bareRow G x ∩ H ⊆ f.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hKeep)
  let C := (H.filter (Bare G x)) ∩ (H.filter (Bare G y))
  have hFour : 4 ≤ C.card := four_marks_two_tens_share_four h hH e hm hw hk hx hy hx10 hy10 hx5 hy5
  have hSeen : C ⊆ f.J.filter (Bare G y) := by
    intro z hz
    obtain ⟨hzx,hzy⟩ := mem_inter.mp hz
    obtain ⟨hzH,hxz⟩ := mem_filter.mp hzx
    exact mem_filter.mpr ⟨hSub (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxz⟩,hzH⟩),(mem_filter.mp hzy).2⟩
  have hCol : 4 ≤ f.totalContacts y := hFour.trans (card_le_card hSeen)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  have hzJ := mem_filter.mp (hSeen hz)
  have hyJ : y ∉ f.J := fun hh => f.independent hh hzJ.1 hzJ.2.1.ne hzJ.2.1
  have hxJ : x ∉ f.J := TwelveHighUpper.omitted_of_positive_low_contacts f.independent
    (show 0 < f.retainedLow x by omega)
  have hFloor : f.floor = 74 := by simp [LocalEndpoint.Endpoint.floor,hf]
  have hTwo := raw_root_tight_other_contacts_at_most_two ctx f hxJ (by omega) y hyJ hyx
  omega

#print axioms four_marks_two_tens_share_four
#print axioms four_marks_grade_ten_eleven_other_ten_impossible

theorem four_marks_ten_profile_root_reaches_twelve
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hGrade : ∀ z ∈ H, bareDegree G z ≤ 9 + (7 - spokes G H z))
    (e : Endpoint G H I) {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (huJ : u ∉ e.J) (hm : e.marks.card = 4) (hn : e.J.card = 10)
    (hw : e.width = 4) (hk : e.markCount = 1) (hr : e.retainedLow u = 6)
    (hd : e.deficit = 4) (hRaw : e.raw = 67) (hxH : x ∈ H) (hx10 : bareDegree G x = 10) :
    ∃ f : Endpoint G H (bareRow G x), f.J.card = 12 ∧ 3 ≤ f.markCount ∧ f.markCount ≤ 4 ∧
      3 ≤ f.retainedLow x ∧ f.retainedLow x + f.deficit + f.lowExcess ≤ 3 * f.markCount - 6 := by
  have hM : 4 ≤ (H.filter (fun v => spokes G H v = 8)).card := hm.ge
  have hTop (z : Fin 67) (hz : z ∈ H) := (four_marks_grade_ten_pure ctx hH hAlpha h hM hz).1
  have hNo6 (z : Fin 67) (hz : z ∈ H) (hb : bareDegree G z = 10) : spokes G H z ≠ 6 := by
    have hh := (h.2 z hz).2 hb.ge
    omega
  obtain ⟨hxJ,hx5,_⟩ := four_marks_ten_grade_ten_root_must_enlarge ctx hH hAlpha h hGrade hTop hNo6
    e huH hu8 huJ hm hn hw hk hr hd hRaw x hxH hx10
  have hOld (z : Fin 67) (hz : z ∈ H) (hxz : Bare G x z) := four_marks_ten_omitted_high_grade_at_most_nine
    ctx hH h e huH hu8 huJ hm hn hw hk hr hd hRaw z hz (fun hzJ => e.independent hxJ hzJ hxz.1.ne hxz.1)
  obtain ⟨f,_,hCases⟩ := four_marks_grade_ten_row_successor_profile ctx hH hAlpha h hm hxH hx10 hx5 hOld
  rcases hCases with ⟨hf,hf2,_,_⟩ | hTwelve
  · let B := (e.J ∩ H).filter (fun z => bareDegree G z = 10)
    obtain ⟨hB,_,hFive⟩ := four_marks_ten_profile_two_grade_tens ctx h hGrade hTop hNo6 e hn hw hk hRaw hd.le
    have hB2 : B.card = 2 := hB
    obtain ⟨y,hy,hyx⟩ := exists_mem_ne (show 1 < B.card by omega) x
    exact False.elim (four_marks_grade_ten_eleven_other_ten_impossible ctx hH h e hm hw hk
      (mem_inter.mpr ⟨hxJ,hxH⟩) (mem_filter.mp hy).1 hyx hx10 (mem_filter.mp hy).2 hx5 (hFive y hy)
      hOld f hf hf2)
  · exact ⟨f,hTwelve⟩

#print axioms four_marks_ten_profile_root_reaches_twelve
end Erdos151.Order67.AfterIsolation
