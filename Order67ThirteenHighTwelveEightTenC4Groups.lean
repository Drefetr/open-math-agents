import Order67ThirteenHighTwelveEightTenC4Frame
import Order67ThirteenHighTwelveEightTenComponentWidth
import Order67ThirteenHighTwelveEightTenIsolateSides
import Order67ThirteenHighTwelveEightTenIsolatePairs

/-! Each isolate terminal selects two vertices on the family four-cycle and two other isolates. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenC4Frame G H)

abbrev cycleSet : Finset (Fin 67) := univ.map f.vertex

noncomputable abbrev isolateSet : Finset (Fin 67) := eightTenHighs G H \ f.cycleSet

theorem cycle_card : f.cycleSet.card = 4 := by simp [cycleSet]

theorem cycle_inter_le_two {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) : (J ∩ f.cycleSet).card ≤ 2 := by
  let T := univ.filter fun i => f.vertex i ∈ J
  have hMap : T.map f.vertex = J ∩ f.cycleSet := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨(mem_filter.mp hi).2,mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
    · intro hx
      obtain ⟨hxJ,hxC⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hxC
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hxJ⟩,rfl⟩
  rw [← hMap,card_map]
  apply cycle_width (by decide) T
  · intro i hi j hj he
    have h := f.cycle_edges i j (Or.inl he.symm)
    exact hJ (mem_filter.mp hi).2 (mem_filter.mp hj).2 h.1.ne h.1
  · intro i hi j hj h
    have h' := f.cycle_edges j i (Or.inr ⟨h.2,by omega⟩)
    exact hJ (mem_filter.mp hj).2 (mem_filter.mp hi).2 h'.1.ne h'.1

theorem isolate_inter_eq_two (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J)
    (h4 : (J ∩ eightTenHighs G H).card = 4)
    (hColumns : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) : (J ∩ f.isolateSet).card = 2 := by
  let P := eightTenHighs G H
  have hOmit := rank_twelve_eight_ten_isolate_complement_independent ctx hH hAlpha hColumns
  have hC4 := f.cycle_card
  have hA := f.cycle_inter_le_two hJ
  have hB := f.cycle_inter_le_two hOmit
  have hEq : (P \ J) ∩ f.cycleSet = f.cycleSet \ J := by
    ext x
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨f.cycle_subset h.1,h.2⟩,h.1⟩⟩
  change ((P \ J) ∩ f.cycleSet).card ≤ 2 at hB
  rw [hEq] at hB
  have hCPart := card_sdiff_add_card_inter f.cycleSet J
  rw [inter_comm] at hCPart
  have hC : (J ∩ f.cycleSet).card = 2 := by omega
  have hD : (J ∩ P) \ (J ∩ f.cycleSet) = J ∩ f.isolateSet := by
    ext x
    simp only [isolateSet,P,mem_sdiff,mem_inter]
    tauto
  have hSub : J ∩ f.cycleSet ⊆ J ∩ P := fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,f.cycle_subset (mem_inter.mp hx).2⟩
  rw [← hD,card_sdiff_of_subset hSub,show (J ∩ P).card = 4 from h4,hC]

#print axioms isolate_inter_eq_two
end Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame
