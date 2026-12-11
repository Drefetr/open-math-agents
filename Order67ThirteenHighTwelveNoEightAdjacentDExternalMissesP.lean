import Order67ThirteenHighTwelveNoEightNineADExternalDegreeBound

/-! Two adjacent D highs cannot also meet either of two P highs under the terminal degree caps. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem adjacent_d_external_misses_both_p
    {G : SimpleGraph (Fin 67)} {O : Finset (Fin 67)} {p r q s : Fin 67}
    (hpO : p ∈ O) (hrO : r ∈ O) (hsO : s ∈ O)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hqs : Bare G q s) (hCap : bareContacts G O q ≤ 2)
    (hMissP : ¬ Bare G q p → bareContacts G O q ≤ 1)
    (hMissR : ¬ Bare G q r → bareContacts G O q ≤ 1) :
    ¬ Bare G q p ∧ ¬ Bare G q r := by
  have hTwoP (hqp : Bare G q p) : 2 ≤ bareContacts G O q := by
    have hSub : ({p,s} : Finset (Fin 67)) ⊆ O.filter (Bare G q) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      . exact mem_filter.mpr ⟨hpO, hqp⟩
      . exact mem_filter.mpr ⟨hsO, hqs⟩
    have hc := card_le_card hSub
    simp [hps] at hc
    exact hc
  have hTwoR (hqr : Bare G q r) : 2 ≤ bareContacts G O q := by
    have hSub : ({r,s} : Finset (Fin 67)) ⊆ O.filter (Bare G q) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      . exact mem_filter.mpr ⟨hrO, hqr⟩
      . exact mem_filter.mpr ⟨hsO, hqs⟩
    have hc := card_le_card hSub
    simp [hrs] at hc
    exact hc
  have hThree (hqp : Bare G q p) (hqr : Bare G q r) : 3 ≤ bareContacts G O q := by
    have hSub : ({p,r,s} : Finset (Fin 67)) ⊆ O.filter (Bare G q) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      . exact mem_filter.mpr ⟨hpO, hqp⟩
      . exact mem_filter.mpr ⟨hrO, hqr⟩
      . exact mem_filter.mpr ⟨hsO, hqs⟩
    have hc := card_le_card hSub
    simp [hpr, hps, hrs] at hc
    exact hc
  constructor
  . intro hqp
    by_cases hqr : Bare G q r
    . have := hThree hqp hqr; omega
    . have := hTwoP hqp; have := hMissR hqr; omega
  . intro hqr
    by_cases hqp : Bare G q p
    . have := hThree hqp hqr; omega
    . have := hTwoR hqr; have := hMissP hqp; omega

#print axioms adjacent_d_external_misses_both_p
end Erdos151.Order67
