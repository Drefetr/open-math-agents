import Order67ThirteenHighTwelveNoEightNoPAImpossible

/-! Retained exclusive low bound in rank-twelve A terminals. -/
namespace Erdos151.Order67
open Finset SimpleGraph
variable {n : Nat} {G : SimpleGraph (Fin n)}

theorem rank_twelve_no_eight_exclusive_of_marked_eleven (deficitBound : ℕ)
    {I H : Finset (Fin n)} {mark : Fin n}
    (hI : G.IsIndepSet I) (hICard : I.card = 11) (hHighCard : (I ∩ H).card = 6)
    (hHCard : H.card = 13) (hMark : mark ∈ H)
    (hOld : ∀ l ∈ I \ H, Bare G mark l)
    (hLow : ∀ l ∈ I \ H, bareDegree G l ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 7)
    (hDeficit : deficitBound ≤ ∑ x ∈ I ∩ H, (7 - bareContacts G (univ \ H) x))
    (hFloor : 74 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) :
    3 + deficitBound ≤ ((I \ H).filter (fun l => bareContacts G H l = 1)).card := by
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
  let oneContact (l : Fin n) := bareContacts G H l = 1
  have hPointwise (l : Fin n) (hl : l ∈ L) :
      1 + (if oneContact l then 0 else 1) ≤ bareContacts G H l := by
    have hBare := hOld l hl
    have hPositive : 0 < bareContacts G H l := by
      exact card_pos.mpr ⟨mark, mem_filter.mpr
        ⟨hMark, ⟨hBare.1.symm, fun ⟨w, hwl, hwm⟩ => hBare.2 ⟨w, hwm, hwl⟩⟩⟩⟩
    by_cases h : oneContact l
    · simpa only [if_pos h, add_zero] using (Nat.succ_le_of_lt hPositive)
    · have hNot : bareContacts G H l ≠ 1 := h
      simp only [h, if_false]
      omega
  have hCount : deficitBound + (L.card + (L.filter fun l => ¬ oneContact l).card) ≤ 7 := by
    have hSum := (Nat.add_le_add_left (sum_le_sum (s := L) hPointwise) deficitBound).trans hTotal
    have hIndicators : (∑ l ∈ L, if oneContact l then (0 : ℕ) else 1) =
        (L.filter fun l => ¬ oneContact l).card := by
      calc
        _ = ∑ l ∈ L, if ¬ oneContact l then (1 : ℕ) else 0 :=
          sum_congr rfl fun l _ => by by_cases h : oneContact l <;> simp [h]
        _ = ∑ _l ∈ L.filter (fun l => ¬ oneContact l), (1 : ℕ) := by rw [sum_filter]
        _ = _ := by simp
    rwa [sum_add_distrib, sum_const, smul_eq_mul, mul_one, hIndicators] at hSum
  have hSplit := card_filter_add_card_filter_not (s := L) oneContact
  change 3 + deficitBound ≤ (L.filter oneContact).card
  omega


#print axioms rank_twelve_no_eight_exclusive_of_marked_eleven
end Erdos151.Order67
