import Order67BarePacking

/-! A low vertex's selected-high contacts are paid for by the remaining excess.
The high-only crossing excess cannot pay for an excess at a low vertex. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A low vertex has at most two selected-high contacts beyond the terminal's
remaining excess. The center need only belong to the designated high set. -/
theorem bareContacts_low_le_remainingExcess_add_two
    {I H : Finset (Fin n)} {m l : Fin n}
    (hI : G.IsIndepSet I) (hmH : m ∈ H) (hlH : l ∉ H) :
    bareContacts G (I ∩ H) l ≤ bareRemainingExcess G H I m + 2 := by
  classical
  by_cases hlI : l ∈ I
  · have hZero : bareContacts G (I ∩ H) l = 0 := by
      unfold bareContacts
      rw [card_eq_zero, filter_eq_empty_iff]
      intro x hx hBare
      exact hI hlI (mem_inter.mp hx).1 hBare.1.ne hBare.1
    rw [hZero]
    exact Nat.zero_le _
  · let O := (univ \ I).erase m
    let V := (H \ I).erase m
    let full (j : Fin n) := bareContacts G I j - 2
    let high (j : Fin n) := bareContacts G (I ∩ H) j - 2
    have hlm : l ≠ m := fun h => hlH (h ▸ hmH)
    have hlO : l ∈ O := mem_erase.mpr ⟨hlm, mem_sdiff.mpr ⟨mem_univ l, hlI⟩⟩
    have hSubset : V ⊆ O.erase l := by
      intro j hj
      obtain ⟨hjm, hj⟩ := mem_erase.mp hj
      obtain ⟨hjH, hjI⟩ := mem_sdiff.mp hj
      have hjl : j ≠ l := fun h => hlH (h ▸ hjH)
      exact mem_erase.mpr ⟨hjl, mem_erase.mpr ⟨hjm,
        mem_sdiff.mpr ⟨mem_univ j, hjI⟩⟩⟩
    have hMono (j : Fin n) : bareContacts G (I ∩ H) j ≤ bareContacts G I j := by
      exact card_le_card (filter_subset_filter (Bare G j) inter_subset_left)
    have hEach (j : Fin n) : high j ≤ full j := Nat.sub_le_sub_right (hMono j) 2
    have hBound : (∑ j ∈ V, high j) ≤ ∑ j ∈ O.erase l, full j :=
      (sum_le_sum fun j _ => hEach j).trans
        (sum_le_sum_of_subset_of_nonneg hSubset fun _ _ _ => Nat.zero_le _)
    have hSplit : (∑ j ∈ O.erase l, full j) + full l = ∑ j ∈ O, full j :=
      sum_erase_add O full hlO
    have hContact := hMono l
    change bareContacts G (I ∩ H) l ≤
      (∑ j ∈ O, full j) - (∑ j ∈ V, high j) + 2
    dsimp only [full, high] at hBound hSplit ⊢
    omega

end Erdos151.Order67
