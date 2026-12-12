import Order67ThirteenHighTwelvePositiveThreeMarksMinimumCore

/-! The edgeless nine-core has exactly one admissible minimum-root row. -/
namespace Erdos151.Order67.HighCut
open Finset SimpleGraph
open scoped Classical

theorem minimum_root_over_edgeless_nine_core_has_empty_row
    {G : SimpleGraph (Fin 67)} {U : Finset (Fin 67)} {r : Fin 67}
    {e : Fin 9 ↪ Fin 67} {R : Finset (Fin 9)}
    (hr : r ∈ U) (he : univ.map e = U.erase r)
    (hRow : ∀ i, i ∈ R ↔ Bare G r (e i))
    (hNoCore : ∀ i j, ¬ Bare G (e i) (e j))
    (hCard : R.card = bareContacts G U r)
    (hMin : ∀ v ∈ U, R.card ≤ bareContacts G U v) : R = ∅ := by
  have heU (i : Fin 9) : e i ∈ U := by
    have hi : e i ∈ univ.map e := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rw [he] at hi
    exact (mem_erase.mp hi).2
  have hOnly (i : Fin 9) (v : Fin 67) (hv : v ∈ U) (hBare : Bare G (e i) v) : v = r := by
    by_contra hne
    have hvMap : v ∈ univ.map e := by rw [he]; exact mem_erase.mpr ⟨hne,hv⟩
    obtain ⟨j,_,hj⟩ := mem_map.mp hvMap
    exact hNoCore i j (hj.symm ▸ hBare)
  have hBound (i : Fin 9) : R.card ≤ if i ∈ R then 1 else 0 := by
    have hLow := hMin (e i) (heU i)
    by_cases hi : i ∈ R
    · have hSub : U.filter (Bare G (e i)) ⊆ {r} := by
        intro v hv
        exact mem_singleton.mpr (hOnly i v (mem_filter.mp hv).1 (mem_filter.mp hv).2)
      have hAtMost : bareContacts G U (e i) ≤ 1 := by
        simpa [bareContacts] using card_le_card hSub
      simp only [hi,if_true]
      omega
    · have hNone : U.filter (Bare G (e i)) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        have hvEq := hOnly i v (mem_filter.mp hv).1 (mem_filter.mp hv).2
        have hBare : Bare G (e i) r := hvEq ▸ (mem_filter.mp hv).2
        have hFlip : Bare G r (e i) := ⟨hBare.1.symm,fun ⟨w,hwr,hwi⟩ => hBare.2 ⟨w,hwi,hwr⟩⟩
        exact hi ((hRow i).mpr hFlip)
      have hZero : bareContacts G U (e i) = 0 := by simp [bareContacts,hNone]
      simp only [hi,if_false]
      omega
  have hCardLe : R.card ≤ 1 := by
    have hh := hBound 0
    split_ifs at hh <;> omega
  have hMissing : ∃ i : Fin 9, i ∉ R := by
    by_contra hn
    have hAll : ∀ i : Fin 9, i ∈ R := by simpa using hn
    have hFull : R = univ := eq_univ_iff_forall.mpr hAll
    have hNine : R.card = 9 := by rw [hFull]; decide
    omega
  obtain ⟨i,hi⟩ := hMissing
  have hZero := hBound i
  simp only [hi,if_false] at hZero
  exact card_eq_zero.mp (by omega)

#print axioms minimum_root_over_edgeless_nine_core_has_empty_row
end Erdos151.Order67.HighCut
