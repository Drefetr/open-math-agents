import Order67ThirteenHighTwelveEightTenTwoP3Frame
import Order67ThirteenHighTwelveEightTenIsolateSides

/-! Independent selections and the center/leaf partition of the two three-paths. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenTwoP3Frame G H)

abbrev pathSet (i : Fin 2) : Finset (Fin 67) := univ.map (f.path i)
abbrev leaves (i : Fin 2) : Finset (Fin 67) := ({0,2} : Finset (Fin 3)).map (f.path i)
abbrev middle (i : Fin 2) : Fin 67 := f.path i 1
noncomputable abbrev isolateSet : Finset (Fin 67) := eightTenHighs G H \ (f.pathSet 0 ∪ f.pathSet 1)
noncomputable abbrev exposeSet : Finset (Fin 67) := f.leaves 0 ∪ f.leaves 1 ∪ f.isolateSet

theorem path_vertex_family (i : Fin 2) (j : Fin 3) : f.path i j ∈ eightTenHighs G H :=
  f.path_subset i (mem_map.mpr ⟨j,mem_univ _,rfl⟩)

theorem isolate_card (h8 : (eightTenHighs G H).card = 8) : f.isolateSet.card = 2 := by
  change (eightTenHighs G H \ (f.pathSet 0 ∪ f.pathSet 1)).card = _
  rw [card_sdiff_of_subset (union_subset (f.path_subset 0) (f.path_subset 1)),h8,
    card_union_of_disjoint f.distinct_paths]
  simp

private def noSuccessors (S : Finset (Fin 3)) : Prop :=
  ∀ a : Fin 3, a ∈ S → ∀ b : Fin 3, b ∈ S → b.val ≠ a.val + 1

private theorem path_three_support_shapes : ∀ S : Finset (Fin 3), noSuccessors S →
    S.card ≤ 2 ∧ (S.card = 2 → S = {0,2}) ∧ (1 ∈ S → S = {1}) := by
  unfold noSuccessors
  decide

private theorem path_three_partition_shapes : ∀ S : Finset (Fin 3), noSuccessors S → noSuccessors (univ \ S) →
    S = {0,2} ∨ S = {1} := by
  unfold noSuccessors
  decide

abbrev pathSupport (J : Finset (Fin 67)) (i : Fin 2) : Finset (Fin 3) := univ.filter fun j => f.path i j ∈ J

theorem path_support_map (J : Finset (Fin 67)) (i : Fin 2) : (f.pathSupport J i).map (f.path i) = J ∩ f.pathSet i := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hj).2,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩
  · intro hx
    obtain ⟨hxJ,hxP⟩ := mem_inter.mp hx
    obtain ⟨j,_,rfl⟩ := mem_map.mp hxP
    exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hxJ⟩,rfl⟩

private theorem path_support_noSuccessors {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (i : Fin 2) :
    noSuccessors (f.pathSupport J i) := by
  intro a ha b hb he
  have hlt : a < b := by change a.val < b.val; omega
  have h := (f.path_edges i a b hlt).mpr he
  exact hJ (mem_filter.mp ha).2 (mem_filter.mp hb).2 h.1.ne h.1

theorem path_selection (i : Fin 2) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) :
    (J ∩ f.pathSet i).card ≤ 2 ∧
    ((J ∩ f.pathSet i).card = 2 → J ∩ f.pathSet i = f.leaves i) ∧
    (f.middle i ∈ J → J ∩ f.pathSet i = {f.middle i}) := by
  have h := path_three_support_shapes (f.pathSupport J i) (f.path_support_noSuccessors hJ i)
  have hEq := f.path_support_map J i
  refine ⟨?_,?_,?_⟩
  · rw [← hEq,card_map]
    exact h.1
  · intro hc
    rw [← hEq,card_map] at hc
    exact hEq.symm.trans (congrArg (Finset.map (f.path i)) (h.2.1 hc))
  · intro hm
    have hs : (1 : Fin 3) ∈ f.pathSupport J i := mem_filter.mpr ⟨mem_univ _,hm⟩
    rw [← hEq,h.2.2 hs,map_singleton]

theorem path_side (i : Fin 2) {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hCompl : G.IsIndepSet (↑(eightTenHighs G H \ J) : Set (Fin 67))) :
    J ∩ f.pathSet i = f.leaves i ∨ J ∩ f.pathSet i = {f.middle i} := by
  have hEq : f.pathSupport (eightTenHighs G H \ J) i = univ \ f.pathSupport J i := by
    ext v
    simp [pathSupport,f.path_vertex_family]
  have hi := f.path_support_noSuccessors hJ i
  have hc := f.path_support_noSuccessors hCompl i
  rw [hEq] at hc
  have h := path_three_partition_shapes (f.pathSupport J i) hi hc
  rw [← f.path_support_map J i]
  rcases h with he | he
  · exact Or.inl (congrArg (Finset.map (f.path i)) he)
  · right
    rw [he,map_singleton]

#print axioms path_selection
#print axioms path_side

theorem leaves_subset (i : Fin 2) : f.leaves i ⊆ f.pathSet i := map_subset_map.mpr (subset_univ _)

theorem leaves_card (i : Fin 2) : (f.leaves i).card = 2 := by
  change (({0,2} : Finset (Fin 3)).map (f.path i)).card = _
  rw [card_map]
  decide

theorem middle_not_leaf (i : Fin 2) : f.middle i ∉ f.leaves i := by
  intro h
  obtain ⟨j,hj,he⟩ := mem_map.mp h
  have he' := (f.path i).injective he
  subst j
  exact (by decide : (1 : Fin 3) ∉ ({0,2} : Finset (Fin 3))) hj

theorem path_disjoint_isolates (i : Fin 2) : Disjoint (f.pathSet i) f.isolateSet := by
  apply Finset.disjoint_left.mpr
  intro x hx hA
  have him : x ∈ f.pathSet 0 ∪ f.pathSet 1 := by
    fin_cases i
    · exact mem_union_left _ hx
    · exact mem_union_right _ hx
  exact (mem_sdiff.mp hA).2 him

theorem path_partition_count (J : Finset (Fin 67)) :
    (J ∩ f.pathSet 0).card + (J ∩ f.pathSet 1).card + (J ∩ f.isolateSet).card = (J ∩ eightTenHighs G H).card := by
  let T := f.pathSet 0 ∪ f.pathSet 1
  have hT : T ⊆ eightTenHighs G H := union_subset (f.path_subset 0) (f.path_subset 1)
  have hDisj : Disjoint (J ∩ f.pathSet 0) (J ∩ f.pathSet 1) :=
    f.distinct_paths.mono inter_subset_right inter_subset_right
  have hS : Disjoint (J ∩ T) (J ∩ f.isolateSet) := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
  rw [← card_union_of_disjoint hDisj,← inter_union_distrib_left]
  change (J ∩ T).card + (J ∩ f.isolateSet).card = _
  rw [← card_union_of_disjoint hS,← inter_union_distrib_left]
  change (J ∩ (T ∪ (eightTenHighs G H \ T))).card = _
  rw [union_sdiff_of_subset hT]

theorem full_support (h8 : (eightTenHighs G H).card = 8)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ6 : (J ∩ eightTenHighs G H).card = 6) :
    J ∩ eightTenHighs G H = f.exposeSet := by
  have hC0 := (f.path_selection 0 hJ).1
  have hC1 := (f.path_selection 1 hJ).1
  have ha := card_le_card (inter_subset_right : J ∩ f.isolateSet ⊆ f.isolateSet)
  rw [f.isolate_card h8] at ha
  have hSum := f.path_partition_count J
  have hPath0 := (f.path_selection 0 hJ).2.1 (by omega)
  have hPath1 := (f.path_selection 1 hJ).2.1 (by omega)
  have hA : J ∩ f.isolateSet = f.isolateSet := by
    apply eq_of_subset_of_card_le inter_subset_right
    rw [f.isolate_card h8]
    omega
  have he : (J ∩ f.pathSet 0) ∪ (J ∩ f.pathSet 1) ∪ (J ∩ f.isolateSet) = J ∩ eightTenHighs G H := by
    rw [← inter_union_distrib_left,← inter_union_distrib_left]
    change J ∩ ((f.pathSet 0 ∪ f.pathSet 1) ∪ (eightTenHighs G H \ (f.pathSet 0 ∪ f.pathSet 1))) = _
    rw [union_sdiff_of_subset (union_subset (f.path_subset 0) (f.path_subset 1))]
  rw [hPath0,hPath1,hA] at he
  exact he.symm

#print axioms full_support
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
