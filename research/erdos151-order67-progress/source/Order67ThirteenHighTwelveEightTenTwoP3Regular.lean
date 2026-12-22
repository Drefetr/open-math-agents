import Order67ThirteenHighTwelveEightTenTwoP3ExteriorCap
import Order67ThirteenHighTwelveEightTenRegularTerminal

/-! Every pair of distinct leaves has a deficit-one terminal at one of its members. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

theorem two_leaves_one_regular (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {x y : ↥(eightTenHighs G H)}
    (hx : x.val ∈ f.allLeaves) (hy : y.val ∈ f.allLeaves) (hne : x ≠ y) : t.deficit x = 1 ∨ t.deficit y = 1 := by
  classical
  have hDX : f.compulsoryDeficit x.val = 1 := by simp [compulsoryDeficit,hx,f.leaf_not_isolate hx]
  have hDY : f.compulsoryDeficit y.val = 1 := by simp [compulsoryDeficit,hy,f.leaf_not_isolate hy]
  have hLX := (f.compulsory_le_exterior x.val x.property).trans (t.row_deficit_budget ctx hH hAlpha x).1
  have hLY := (f.compulsory_le_exterior y.val y.property).trans (t.row_deficit_budget ctx hH hAlpha y).1
  by_contra hn
  have hxlt : f.compulsoryDeficit x.val < t.deficit x := by omega
  have hylt : f.compulsoryDeficit y.val < t.deficit y := by omega
  exact hne (f.at_most_one_extra t ctx hH hAlpha h8 x y hxlt hylt)

theorem regular_support (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (i : Fin 2) (a : Fin 3) (ha : a ≠ 1)
    (hReg : t.deficit ⟨f.path i a,f.path_vertex_family i a⟩ = 1)
    {y : Fin 67} (hy : y ∈ H \ eightTenHighs G H) (hay : Bare G (f.path i a) y) :
    let J := t.anchors ⟨f.path i a,f.path_vertex_family i a⟩
    y ∈ J ∧ J ∩ f.isolateSet = f.isolateSet ∧ (∀ j : Fin 2, j ≠ i → J ∩ f.pathSet j = f.leaves j) ∧
      J ∩ f.pathSet i = {f.middle i} ∧ bareDegree G y = 10 ∧ spokes G H y = 7 ∧
      ∀ w ≠ f.path i a, bareContacts G J w ≤ 2 := by
  classical
  intro J
  let P := eightTenHighs G H
  let x : P := ⟨f.path i a,f.path_vertex_family i a⟩
  have hJ := t.indep x
  have hxH := (filter_subset _ _) x.property
  obtain ⟨h5,hHRow,hy10,hy7,hOff⟩ := rank_twelve_eight_ten_regular_terminal ctx hH hAlpha hxH hy hay hJ
    (t.card x) (t.width x) (t.keep x) (t.retained x).ge (t.total_contacts x) hReg
  change (J ∩ P).card = 5 at h5
  have hyJ : y ∈ J := by
    have hyI : y ∈ J ∩ H := by rw [hHRow]; exact mem_insert_self _ _
    exact (mem_inter.mp hyI).1
  have hmH : f.middle i ∈ H := (filter_subset _ _) (f.path_vertex_family i 1)
  have ham : Bare G (f.path i a) (f.middle i) := (f.path_adjacency i a 1).mpr (Or.inr ⟨ha,rfl⟩)
  have hmJ : f.middle i ∈ J := t.keep x (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,ham⟩,hmH⟩)
  have hOwn : J ∩ f.pathSet i = {f.middle i} := (f.path_selection i hJ).2.2 hmJ
  have hOwn1 : (J ∩ f.pathSet i).card = 1 := by rw [hOwn,card_singleton]
  have hCap (j : Fin 2) : (J ∩ f.pathSet j).card ≤ 2 := (f.path_selection j hJ).1
  have hCap0 := hCap 0
  have hCap1 := hCap 1
  have hA := card_le_card (inter_subset_right : J ∩ f.isolateSet ⊆ f.isolateSet)
  rw [f.isolate_card h8] at hA
  have hCut := f.path_partition_count J
  change _ = (J ∩ P).card at hCut
  have hIdx : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  have hOne : (J ∩ f.pathSet 0).card = 1 ∨ (J ∩ f.pathSet 1).card = 1 :=
    hIdx.elim (fun h => Or.inl (h ▸ hOwn1)) (fun h => Or.inr (h ▸ hOwn1))
  have hACard : (J ∩ f.isolateSet).card = 2 := by omega
  have hA' : J ∩ f.isolateSet = f.isolateSet := eq_of_subset_of_card_le inter_subset_right ((f.isolate_card h8).trans hACard.symm).le
  refine ⟨hyJ,hA',?_,hOwn,hy10,hy7,hOff⟩
  intro j hji
  have hIJ : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by fin_cases i <;> fin_cases j <;> simp_all
  have hTwo : (J ∩ f.pathSet j).card = 2 := by
    rcases hIJ with ⟨hi,hj⟩ | ⟨hi,hj⟩
    · have hh : (J ∩ f.pathSet 0).card = 1 := hi ▸ hOwn1
      rw [hj]
      omega
    · have hh : (J ∩ f.pathSet 1).card = 1 := hi ▸ hOwn1
      rw [hj]
      omega
  exact (f.path_selection j hJ).2.1 hTwo

#print axioms two_leaves_one_regular
#print axioms regular_support

theorem regular_leaf_exists (t : EightTenTerminalFamily G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) (i : Fin 2) :
    ∃ a : Fin 3, a ≠ 1 ∧ t.deficit ⟨f.path i a,f.path_vertex_family i a⟩ = 1 := by
  let A : eightTenHighs G H := ⟨f.path i 0,f.path_vertex_family i 0⟩
  let B : eightTenHighs G H := ⟨f.path i 2,f.path_vertex_family i 2⟩
  have hMem (j : Fin 3) (hj : j ≠ 1) : f.path i j ∈ f.allLeaves := by
    fin_cases i
    · exact mem_union_left _ (f.leaves_lookup 0 j hj)
    · exact mem_union_right _ (f.leaves_lookup 1 j hj)
  have hNe : A ≠ B := fun h => (by decide : (0 : Fin 3) ≠ 2) ((f.path i).injective (congrArg Subtype.val h))
  rcases f.two_leaves_one_regular t ctx hH hAlpha h8 (hMem 0 (by decide)) (hMem 2 (by decide)) hNe with h | h
  · exact ⟨0,by decide,h⟩
  · exact ⟨2,by decide,h⟩

#print axioms regular_leaf_exists
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
