import Order67ThirteenHighTwelveSevenSpokeTwoP3Middle

/-! The regular middle terminal supplies a three-high-spoke exterior anchor. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

open Classical in
theorem one_isolate_regular_exterior (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP7 : (eightTenHighs G H).card = 7) :
    ∃ i : Fin 2, ∃ w ∈ H \ eightTenHighs G H,
      let J := t.anchors ⟨f.middle i,f.path_vertex_family i 1⟩
      w ∈ J ∧ J ∩ eightTenHighs G H = f.exposeSet ∧ bareContacts G H w = 3 ∧
        (∀ x ∈ eightTenHighs G H, ¬ Bare G w x) ∧
        ∀ x ≠ f.middle i, bareContacts G J x ≤ 2 := by
  let P := eightTenHighs G H
  obtain ⟨i,hi⟩ := f.one_isolate_middle_deficit_one t ctx hH hAlpha hP7
  let m : P := ⟨f.middle i,f.path_vertex_family i 1⟩
  let J := t.anchors m
  let S := J ∩ H
  let T := J ∩ P
  have hPH : P ⊆ H := filter_subset _ _
  have hTS : T ⊆ S := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hPH (mem_inter.mp h).2⟩
  have hD : t.deficit m = 1 := hi
  have hCount := (t.row_deficit_budget ctx hH hAlpha m).2.1
  change 6 ≤ T.card + t.deficit m at hCount
  have hCap : T.card ≤ 5 := f.one_isolate_family_cap hP7 (t.indep m)
  have hT5 : T.card = 5 := by omega
  have hExpose : T = f.exposeSet := f.one_isolate_five_support hP7 (t.indep m) hT5
  have hS6 : S.card = 6 := t.width m
  have hOne : 0 < (S \ T).card := by rw [card_sdiff_of_subset hTS,hS6,hT5]; decide
  obtain ⟨w,hw⟩ := card_pos.mp hOne
  have hwS := (mem_sdiff.mp hw).1
  have hwJ := (mem_inter.mp hwS).1
  have hwX : w ∈ H \ P := mem_sdiff.mpr
    ⟨(mem_inter.mp hwS).2,fun hwP => (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨hwJ,hwP⟩)⟩
  obtain ⟨_,_,hw10,hw7,hOff⟩ := rank_twelve_eight_ten_regular_terminal_with_exterior ctx hH hAlpha
    (hPH m.property) hwX hwJ (t.indep m) (t.card m) (t.width m) (t.retained m).ge (t.total_contacts m) hD
  obtain ⟨hSum,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) w
  have hw3 : bareContacts G H w = 3 := by omega
  have hMiss (x : Fin 67) (hx : x ∈ P) : ¬ Bare G w x := by
    intro hb
    by_cases hSel : x ∈ f.exposeSet
    · exact t.indep m hwJ (mem_inter.mp (hExpose.symm ▸ hSel)).1 hb.1.ne hb.1
    · have hxCore : x ∈ f.pathSet 0 ∪ f.pathSet 1 := by
        by_contra hxNo
        exact hSel (mem_union_right _ (mem_sdiff.mpr ⟨hx,hxNo⟩))
      have hInner (j : Fin 2) (hj : x ∈ f.pathSet j) : x = f.middle j := by
        obtain ⟨a,_,ha⟩ := mem_map.mp hj
        by_contra he
        have hNE : a ≠ 1 := fun h => he (ha.symm.trans (congrArg (f.path j) h))
        have hEnd : f.path j a ∈ f.leaves j := by
          apply mem_map.mpr
          refine ⟨a,?_,rfl⟩
          fin_cases a <;> simp_all
        have hIn : x ∈ f.allLeaves := by
          rw [← ha]
          fin_cases j
          · exact mem_union_left _ hEnd
          · exact mem_union_right _ hEnd
        exact hSel (mem_union_left _ hIn)
      obtain ⟨j,hj⟩ : ∃ j, x = f.middle j :=
        (mem_union.mp hxCore).elim (fun h => ⟨0,hInner 0 h⟩) (fun h => ⟨1,hInner 1 h⟩)
      have hTwo := family_degree_cut (f.path_vertex_family j 1)
      have hMid := f.middle_internal_contacts j
      have hPos : 0 < bareContacts G (H \ P) (f.middle j) := card_pos.mpr
        ⟨w,mem_filter.mpr ⟨hwX,hj ▸ flipBare hb⟩⟩
      change bareContacts G (H \ P) (f.middle j) + bareContacts G P (f.middle j) = 2 at hTwo
      change bareContacts G P (f.middle j) = 2 at hMid
      omega
  exact ⟨i,w,hwX,hwJ,hExpose,hw3,hMiss,hOff⟩

#print axioms one_isolate_regular_exterior
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
