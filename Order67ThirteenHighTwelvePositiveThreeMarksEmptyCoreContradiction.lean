import Order67ThirteenHighTwelvePositiveThreeMarksEmptyCore
import Order67ThirteenHighTwelveMarkedTwoLargeHighs

/-! The edgeless minimum-root core cannot occur in the original graph. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open ElevenHighThirteen (spokes bare_grade_spoke_split)
open scoped Classical

theorem original_three_marks_edgeless_minimum_core_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ S, Safe G S → S.card ≤ 13) (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    let M := H.filter fun z => spokes G H z = 8
    let U := H \ M
    M.card = 3 → ∀ {r : Fin 67} {e : Fin 9 ↪ Fin 67} {R : Finset (Fin 9)},
      r ∈ U → univ.map e = U.erase r →
      (∀ i, i ∈ R ↔ Bare G r (e i)) →
      (∀ i j, ¬ Bare G (e i) (e j)) →
      R.card = bareContacts G U r →
      (∀ v ∈ U, R.card ≤ bareContacts G U v) → False := by
  intro H M U hm r e R hr he hRow hNoCore hCard hMin
  have hMH : M ⊆ H := filter_subset _ _
  have hrH : r ∈ H := (mem_sdiff.mp hr).1
  have hPos : 1 ≤ M.card := by omega
  have hConclusion := AfterIsolation.original_graph_after_isolation hG hc hn ha hPos
  have hIso : ∀ u ∈ M, ∀ v ∈ H, ¬ Bare G u v := by
    intro u hu v hv huv
    exact ((hConclusion.1 u (hMH hu) (mem_filter.mp hu).2).1 v hv) huv.1
  have hEmpty := minimum_root_over_edgeless_nine_core_has_empty_row hr he hRow hNoCore hCard hMin
  have hRoot : ∀ v ∈ H, ¬ Bare G r v :=
    (empty_nine_row_iff_isolated_high hrH hMH he hRow hIso).mp hEmpty
  have hAll : ∀ x ∈ H, ∀ y ∈ H, ¬ Bare G x y := by
    intro x hx y hy hxy
    by_cases hxM : x ∈ M
    · exact hIso x hxM y hy hxy
    by_cases hyM : y ∈ M
    · have hFlip : Bare G y x := ⟨hxy.1.symm,fun ⟨w,hwy,hwx⟩ => hxy.2 ⟨w,hwx,hwy⟩⟩
      exact hIso y hyM x hx hFlip
    by_cases hxR : x = r
    · subst x
      exact hRoot y hy hxy
    by_cases hyR : y = r
    · subst y
      have hFlip : Bare G r x := ⟨hxy.1.symm,fun ⟨w,hwr,hwx⟩ => hxy.2 ⟨w,hwx,hwr⟩⟩
      exact hRoot x hx hFlip
    have hxMap : x ∈ univ.map e := by
      rw [he]
      exact mem_erase.mpr ⟨hxR,mem_sdiff.mpr ⟨hx,hxM⟩⟩
    have hyMap : y ∈ univ.map e := by
      rw [he]
      exact mem_erase.mpr ⟨hyR,mem_sdiff.mpr ⟨hy,hyM⟩⟩
    obtain ⟨i,_,hi⟩ := mem_map.mp hxMap
    obtain ⟨j,_,hj⟩ := mem_map.mp hyMap
    have hh := hNoCore i j
    rw [hi,hj] at hh
    exact hh hxy
  obtain ⟨x,hx,_,_,_,_,hx9,_⟩ :=
    AfterIsolation.original_positive_marks_independent_large_pair hG hc hn ha hPos
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hBig
    exact hv (mem_filter.mpr ⟨mem_univ _,hBig⟩)
  have hSp := bare_low_spokes_le_eight hG hn hLow x
  have hContact : bareContacts G H x = 0 := by
    have hh : H.filter (Bare G x) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hAll x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2
    simp [bareContacts,hh]
  have hSplit := bare_grade_spoke_split (G := G) (H := H) x
  omega

#print axioms original_three_marks_edgeless_minimum_core_impossible
end Erdos151.Order67.HighCut
