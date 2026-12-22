import Order67ThirteenHighTwelveEightTenTwoP3Budget
import Order67ThirteenHighTwelveEightTenZeroDeficit

/-! The six-high zero-deficit terminal bounds every exterior family column by two. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

theorem leaves_lookup (i : Fin 2) (j : Fin 3) (h : j ≠ 1) : f.path i j ∈ f.leaves i := by
  have hj : j = 0 ∨ j = 2 := by fin_cases j <;> simp_all
  exact mem_map.mpr ⟨j,by simp [hj],rfl⟩

theorem family_external_in_expose {x y : Fin 67} (hx : x ∈ eightTenHighs G H)
    (hy : y ∈ H \ eightTenHighs G H) (hxy : Bare G x y) : x ∈ f.exposeSet := by
  classical
  have hPath (i : Fin 2) (hxP : x ∈ f.pathSet i) : x ∈ f.leaves i := by
    obtain ⟨j,_,rfl⟩ := mem_map.mp hxP
    by_cases hj : j = 1
    · subst j
      have hExt := family_degree_cut (f.path_vertex_family i 1)
      change bareContacts G (H \ eightTenHighs G H) (f.middle i) + bareContacts G (eightTenHighs G H) (f.middle i) = 2 at hExt
      have hMid := f.middle_internal_contacts i
      have hPos := card_pos.mpr (show ((H \ eightTenHighs G H).filter (Bare G (f.middle i))).Nonempty from
        ⟨y,mem_filter.mpr ⟨hy,hxy⟩⟩)
      change 0 < bareContacts G (H \ eightTenHighs G H) (f.middle i) at hPos
      omega
    · exact f.leaves_lookup i j hj
  by_cases h : x ∈ f.pathSet 0 ∪ f.pathSet 1
  · exact mem_union_left _ ((mem_union.mp h).elim (fun h => mem_union_left _ (hPath 0 h)) (fun h => mem_union_right _ (hPath 1 h)))
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)

theorem exists_zero_middle (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∃ i : Fin 2, t.deficit ⟨f.middle i,f.path_vertex_family i 1⟩ = 0 := by
  classical
  let P := eightTenHighs G H
  let a : P := ⟨f.middle 0,f.path_vertex_family 0 1⟩
  let b : P := ⟨f.middle 1,f.path_vertex_family 1 1⟩
  by_contra hn
  have hPosA : 0 < t.deficit a := by
    by_contra h
    exact hn ⟨0,by change t.deficit a = 0; omega⟩
  have hPosB : 0 < t.deficit b := by
    by_contra h
    exact hn ⟨1,by change t.deficit b = 0; omega⟩
  have hZero (i : Fin 2) : f.compulsoryDeficit (f.middle i) = 0 := by
    obtain ⟨hL,hI⟩ := f.middle_not_exposed i
    simp [compulsoryDeficit,hL,hI]
  have ha : f.compulsoryDeficit a.val < t.deficit a := by change f.compulsoryDeficit (f.middle 0) < _; rwa [hZero]
  have hb : f.compulsoryDeficit b.val < t.deficit b := by change f.compulsoryDeficit (f.middle 1) < _; rwa [hZero]
  have hEq := f.at_most_one_extra t ctx hH hAlpha h8 a b ha hb
  have he : f.middle 0 = f.middle 1 := congrArg Subtype.val hEq
  have hA : f.middle 0 ∈ f.pathSet 0 := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  have hB : f.middle 1 ∈ f.pathSet 1 := mem_map.mpr ⟨1,mem_univ _,rfl⟩
  exact Finset.disjoint_left.mp f.distinct_paths hA (he.symm ▸ hB)

include f in
theorem exterior_family_cap (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∀ y ∈ H \ eightTenHighs G H, bareContacts G (eightTenHighs G H) y ≤ 2 := by
  classical
  let P := eightTenHighs G H
  obtain ⟨i,hi⟩ := f.exists_zero_middle t ctx hH hAlpha h8
  let x : P := ⟨f.middle i,f.path_vertex_family i 1⟩
  let J := t.anchors x
  have hxH := (filter_subset _ _) x.property
  obtain ⟨hEq,hOff⟩ := rank_twelve_eight_ten_zero_deficit_terminal ctx hH hAlpha hxH (t.indep x)
    (t.card x) (t.width x) (t.retained x).ge (t.total_contacts x) hi
  have hSix : (J ∩ P).card = 6 := by change (J ∩ H) = (J ∩ P) at hEq; rw [← hEq]; exact t.width x
  have hFull := f.full_support h8 (t.indep x) hSix
  intro y hy
  have hYX : y ≠ x.val := fun h => (mem_sdiff.mp hy).2 (h.symm ▸ x.property)
  have hSub : P.filter (Bare G y) ⊆ J.filter (Bare G y) := by
    intro v hv
    obtain ⟨hvP,hyv⟩ := mem_filter.mp hv
    have hvS := f.family_external_in_expose hvP hy (flipBare hyv)
    exact mem_filter.mpr ⟨(mem_inter.mp (hFull.symm ▸ hvS)).1,hyv⟩
  have h := card_le_card hSub
  change bareContacts G P y ≤ bareContacts G J y at h
  exact h.trans (hOff y hYX)

#print axioms exterior_family_cap
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
