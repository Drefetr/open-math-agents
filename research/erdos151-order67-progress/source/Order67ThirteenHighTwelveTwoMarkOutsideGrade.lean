import Order67ThirteenHighTwelveTwoMarksNoSecondTen
import Order67ThirteenHighTwelveTwoMarkOutsideDegree

/-! In the two-mark probe, each outside grade-ten high sees all other outside highs. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem two_mark_outside_grade_ten_geometry
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : 2 ≤ (H.filter fun u => spokes G H u = 8).card)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    {x : Fin 67} (e : LocalEndpoint.Endpoint G H (bareRow G x))
    (hxH : x ∈ H) (hxJ : x ∉ e.J) (hWidth : e.width = 8)
    (hKeep : bareRow G x ∩ H ⊆ e.J)
    (hCols : ∀ y ∈ (H \ e.J).erase x, bareContacts G (e.J ∩ H) y = 2) :
    let Y := (H \ e.J).erase x
    ∀ y ∈ Y, bareDegree G y ≤ 10 ∧
      (bareDegree G y = 10 → spokes G H y = 5 ∧ ∀ z ∈ Y.erase y, Bare G y z) := by
  intro Y
  obtain ⟨hY4,hYDeg⟩ := two_mark_outside_high_degree_le_five hH e hxH hxJ hWidth hKeep hCols
  have hNoP := two_marks_no_second_ten_six_outside ctx hH hAlpha hP hIso hCount hGrade hTight e hxH hKeep hCols
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨t,hbt,hat⟩ => h.2 ⟨t,hat,hbt⟩⟩
  intro y hy
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hyJ := (mem_sdiff.mp (mem_erase.mp hy).2).2
  have hyCap := hGrade y hyH
  have hyDegree := hYDeg y hy
  obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) y
  rw [he] at hc
  have hy10 : bareDegree G y ≤ 10 := by omega
  refine ⟨hy10,?_⟩
  intro hb10
  have hy6 : spokes G H y ≠ 6 := fun h => hNoP y hy ⟨hb10,h⟩
  have hy5 : spokes G H y = 5 := by omega
  have hR5 : (H.filter (Bare G y)).card = 5 := by
    change bareContacts G H y = 5
    omega
  have hyxBare : ¬ Bare G y x := by
    intro h
    have hyOld : y ∈ bareRow G x ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm h⟩,hyH⟩
    exact hyJ (hKeep hyOld)
  let A := (e.J ∩ H).filter (Bare G y)
  let B := Y.erase y
  have hSub : H.filter (Bare G y) ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hzH,hyz⟩ := mem_filter.mp hz
    by_cases hzJ : z ∈ e.J
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ,hzH⟩,hyz⟩)
    · have hzx : z ≠ x := fun h => hyxBare (h ▸ hyz)
      have hzY : z ∈ Y := mem_erase.mpr ⟨hzx,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩
      exact mem_union_right _ (mem_erase.mpr ⟨hyz.1.ne.symm,hzY⟩)
  have hA2 : A.card = 2 := hCols y hy
  have hB3 : B.card = 3 := by
    change (Y.erase y).card = 3
    rw [card_erase_of_mem hy,hY4]
  have hDis : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB => by
    have hzJ := (mem_inter.mp (mem_filter.mp hzA).1).1
    have hzY := mem_of_mem_erase hzB
    exact (mem_sdiff.mp (mem_erase.mp hzY).2).2 hzJ
  have hEq : H.filter (Bare G y) = A ∪ B := eq_of_subset_of_card_le hSub (by
    rw [card_union_of_disjoint hDis,hA2,hB3,hR5])
  refine ⟨hy5,?_⟩
  intro z hz
  have hzRow : z ∈ H.filter (Bare G y) := hEq.symm ▸ mem_union_right A hz
  exact (mem_filter.mp hzRow).2

#print axioms two_mark_outside_grade_ten_geometry
end Erdos151.Order67.AfterIsolation
