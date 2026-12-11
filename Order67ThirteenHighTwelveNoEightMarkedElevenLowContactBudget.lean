import Order67ThirteenHighTwelveNoEightNoPAImpossible

/-! Retained exclusive low bound in rank-twelve A terminals. -/
namespace Erdos151.Order67
open Finset SimpleGraph
variable {n : Nat} {G : SimpleGraph (Fin n)}

theorem rank_twelve_no_eight_marked_eleven_low_contact_budget (deficitBound : ℕ)
    {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11) (hHighCard : (I ∩ H).card = 6)
    (hHCard : H.card = 13) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : deficitBound ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    deficitBound + (∑ l ∈ I \ H, bareContacts G H l) ≤ 7 := by
  classical
  let L := I \ H
  let S := I ∩ H
  let Y := H \ I
  have hLCard : L.card = 5 := by
    have hSize := card_sdiff_add_card_inter I H
    change L.card + (I ∩ H).card = I.card at hSize
    omega
  have hYCard : Y.card = 7 := by
    have hSize := card_sdiff_add_card_inter H I
    rw [inter_comm H I] at hSize
    change Y.card + (I ∩ H).card = H.card at hSize
    omega
  have hSpokeSum :
      (∑ x ∈ S, bareContacts G (univ \ H) x) +
        ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) = 42 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ S, (7 : ℕ) := sum_congr rfl fun x hx => by
        have := hSpokes x hx
        omega
      _ = 42 := by simp [S, hHighCard]
  have hBudget := effective_sum_add_low_contacts_to_highs_le (G := G) hI hLow
  change (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
      ∑ y ∈ Y, bareContacts G L y ≤
    5 * L.card + (∑ x ∈ S, bareContacts G (univ \ H) x) + 2 * Y.card at hBudget
  have hDeficit' : deficitBound ≤ ∑ x ∈ S, (7 - bareContacts G (univ \ H) x) := hDeficit
  have hTotal : deficitBound + (∑ l ∈ L, bareContacts G H l) ≤ 7 := by
    have hAll : (∑ y ∈ Y, bareContacts G L y) = ∑ y ∈ H, bareContacts G L y := by
      apply sum_subset sdiff_subset
      intro y hy hyOut
      have hyI : y ∈ I := by
        by_contra h
        exact hyOut (mem_sdiff.mpr ⟨hy, h⟩)
      unfold bareContacts
      rw [card_eq_zero, filter_eq_empty_iff]
      intro l hl hBare
      exact hI hyI (mem_sdiff.mp hl).1 hBare.1.ne hBare.1
    rw [sum_bareContacts_comm, ← hAll]
    omega
  exact hTotal

#print axioms rank_twelve_no_eight_marked_eleven_low_contact_budget
end Erdos151.Order67
