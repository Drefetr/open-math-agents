import Order67ThirteenHighTwelveAllNineIncidenceProbes

/-! Retained lows spend the unused high-column incidence and excess allowance. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem AllNineProbe.retained_offcenter_incidence_bound
    {G : SimpleGraph (Fin 67)} {H D : Finset (Fin 67)} {v : Fin 67}
    {n t r floor : ℕ} (P : AllNineProbe G H v n t r floor)
    (hDH : D ⊆ H) (hvD : v ∈ D) :
    let R := P.low.filter (Bare G v)
    let C := (D \ P.high).filter (fun q => q ≠ v ∧ ¬ Bare G v q)
    let E (q : Fin 67) := bareContacts G P.high q + (if q = v then r else 0) - 2
    (∑ l ∈ R, (bareContacts G D l - 1)) + (∑ q ∈ H \ P.high, E q) + floor ≤
      5 * n + 4 * t + ∑ q ∈ C, (2 - bareContacts G P.high q) := by
  intro R C E
  let O := H \ P.high
  let X (q : Fin 67) := bareContacts G P.high q + bareContacts G P.low q - 2
  have hCO : C ⊆ O := fun q hq => by
    obtain ⟨h, _⟩ := mem_filter.mp hq
    exact mem_sdiff.mpr ⟨hDH (mem_sdiff.mp h).1, (mem_sdiff.mp h).2⟩
  have hSort (q : Fin 67) (hq : q ∈ O) : E q ≤ X q := by
    by_cases h : q = v
    · subst q
      have hr := P.retained_le
      change bareContacts G P.high v + _ - _ ≤ _
      simpa [X, E] using Nat.sub_le_sub_right (Nat.add_le_add_left hr (bareContacts G P.high v)) 2
    · simp only [E, X, if_neg h, add_zero]
      omega
  have hCe (q : Fin 67) (hq : q ∈ C) :
      bareContacts G R q + E q ≤ X q + (2 - bareContacts G P.high q) := by
    have hne := (mem_filter.mp hq).2.1
    have hR : bareContacts G R q ≤ bareContacts G P.low q :=
      card_le_card (filter_subset_filter _ (filter_subset _ _))
    change bareContacts G R q + (bareContacts G P.high q + (if q = v then r else 0) - 2) ≤ _
    simp only [hne, if_false, add_zero, X]
    omega
  have hOld (l : Fin 67) (hl : l ∈ R) : bareContacts G D l - 1 = bareContacts G C l := by
    have hvL := (mem_filter.mp hl).2
    have he : D.filter (Bare G l) = insert v (C.filter (Bare G l)) := by
      ext q
      simp only [mem_filter, mem_insert]
      constructor
      · intro ⟨hqD,hLq⟩
        by_cases hqv : q = v
        · exact Or.inl hqv
        · have hqX : q ∉ P.high := by
            intro hq
            exact P.independent (Or.inr (mem_filter.mp hl).1)
              (Or.inl hq) hLq.1.ne hLq.1
          have hnB : ¬ Bare G v q := fun h => h.2 ⟨l, hvL.1.symm, hLq.1⟩
          exact Or.inr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨hqD,hqX⟩, hqv, hnB⟩,hLq⟩
      · rintro (rfl | ⟨h, hLq⟩)
        · exact ⟨hvD, flipBare hvL⟩
        · exact ⟨(mem_sdiff.mp (mem_filter.mp h).1).1, hLq⟩
    unfold bareContacts
    rw [he, card_insert_of_notMem (fun h => (mem_filter.mp (mem_filter.mp h).1).2.1 rfl)]
    omega
  have hSum : (∑ l ∈ R, (bareContacts G D l - 1)) = ∑ q ∈ C, bareContacts G R q := by
    rw [show (∑ l ∈ R, (bareContacts G D l - 1)) = ∑ l ∈ R, bareContacts G C l from
      sum_congr rfl hOld, sum_bareContacts_comm R C]
  have hGo : (∑ q ∈ C, bareContacts G R q) + (∑ q ∈ O, E q) ≤
      (∑ q ∈ O, X q) + ∑ q ∈ C, (2 - bareContacts G P.high q) := by
    have hi := sum_le_sum hCe
    rw [sum_add_distrib, sum_add_distrib] at hi
    have hj := sum_le_sum (s := O \ C) (f := E) (g := X) (fun q hq => hSort q (mem_sdiff.mp hq).1)
    have he := sum_sdiff (f := E) hCO
    have hx := sum_sdiff (f := X) hCO
    omega
  have hB := P.budget
  change floor + (∑ q ∈ O, X q) ≤ 5 * n + 4 * t at hB
  change (∑ l ∈ R, (bareContacts G D l - 1)) + (∑ q ∈ O, E q) + floor ≤ _
  rw [hSum]
  omega

#print axioms AllNineProbe.retained_offcenter_incidence_bound
end Erdos151.Order67.RankTwelveCrossing
