import Order67ThirteenHighTwelveEightTenP5Frame
import Order67ThirteenHighTwelveEightTenIsolateSides

/-! Independent supports on the five family path vertices. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

private def noSuccessors (S : Finset (Fin 5)) : Prop :=
  ∀ x : Fin 5, x ∈ S → ∀ y : Fin 5, y ∈ S → y.val ≠ x.val + 1

private theorem path_five_support_shapes : ∀ S : Finset (Fin 5), noSuccessors S →
    S.card ≤ 3 ∧ (3 ≤ S.card → S = {0,2,4}) ∧ (2 ∉ S → S.card ≤ 2) := by
  unfold noSuccessors
  decide

private theorem path_five_partition_shapes : ∀ S : Finset (Fin 5), noSuccessors S → noSuccessors (univ \ S) →
    S = {0,2,4} ∨ S = {1,3} := by
  unfold noSuccessors
  decide

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenP5Frame G H)

abbrev pathSet : Finset (Fin 67) := univ.map f.vertex
noncomputable abbrev isolateSet : Finset (Fin 67) := eightTenHighs G H \ f.pathSet
abbrev alternate : Finset (Fin 67) := ({0,2,4} : Finset (Fin 5)).map f.vertex
abbrev otherAlternate : Finset (Fin 67) := ({1,3} : Finset (Fin 5)).map f.vertex

abbrev pathSupport (J : Finset (Fin 67)) : Finset (Fin 5) := univ.filter fun i => f.vertex i ∈ J

theorem path_support_map (J : Finset (Fin 67)) : (f.pathSupport J).map f.vertex = J ∩ f.pathSet := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  · intro hx
    obtain ⟨hxJ,hxP⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_map.mp hxP
    exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxJ⟩,rfl⟩

private theorem path_support_noSuccessors {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) :
    noSuccessors (f.pathSupport J) := by
  intro i hi j hj hNext
  have hij : i < j := by change i.val < j.val; omega
  have hb := (f.path_edges i j hij).mpr hNext
  exact hJ (mem_filter.mp hi).2 (mem_filter.mp hj).2 hb.1.ne hb.1

theorem path_support_alternates {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hC : G.IsIndepSet (↑(eightTenHighs G H \ J) : Set (Fin 67))) :
    J ∩ f.pathSet = f.alternate ∨ J ∩ f.pathSet = f.otherAlternate := by
  have hCompl : f.pathSupport (eightTenHighs G H \ J) = univ \ f.pathSupport J := by
    ext i
    have hi := f.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    simp [pathSupport,hi]
  have hS := f.path_support_noSuccessors hJ
  have hT := f.path_support_noSuccessors hC
  rw [hCompl] at hT
  rcases path_five_partition_shapes (f.pathSupport J) hS hT with he | he
  · exact Or.inl ((f.path_support_map J).symm.trans (congrArg (Finset.map f.vertex) he))
  · exact Or.inr ((f.path_support_map J).symm.trans (congrArg (Finset.map f.vertex) he))

theorem path_support_le_three {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) : (J ∩ f.pathSet).card ≤ 3 := by
  rw [← f.path_support_map J,card_map]
  exact (path_five_support_shapes _ (f.path_support_noSuccessors hJ)).1

theorem path_support_three_is_alternate {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (h3 : 3 ≤ (J ∩ f.pathSet).card) : J ∩ f.pathSet = f.alternate := by
  rw [← f.path_support_map J,card_map] at h3
  have h := (path_five_support_shapes _ (f.path_support_noSuccessors hJ)).2.1 h3
  exact (f.path_support_map J).symm.trans (congrArg (Finset.map f.vertex) h)

theorem path_support_omitting_middle {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (hMiss : f.vertex 2 ∉ J) : (J ∩ f.pathSet).card ≤ 2 := by
  rw [← f.path_support_map J,card_map]
  exact (path_five_support_shapes _ (f.path_support_noSuccessors hJ)).2.2 (fun h => hMiss (mem_filter.mp h).2)

#print axioms path_support_alternates
#print axioms path_support_omitting_middle
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
