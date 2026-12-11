import Order67BarePacking

/-! Counting ambient bare contacts on the high supports of rank-twelve terminals. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H X A : Finset (Fin 67)}

theorem flipBare {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

open Classical in
theorem neighbor_mem_of_full_contacts
    (hX : X ⊆ H) {v w : Fin 67}
    (hFull : bareContacts G H v ≤ bareContacts G X v)
    (hw : w ∈ H) (hvw : Bare G v w) : w ∈ X := by
  have hEq : X.filter (Bare G v) = H.filter (Bare G v) :=
    eq_of_subset_of_card_le (filter_subset_filter _ hX) hFull
  have hw' : w ∈ H.filter (Bare G v) := mem_filter.mpr ⟨hw, hvw⟩
  rw [← hEq] at hw'
  exact (mem_filter.mp hw').1

open Classical in
theorem omitted_a_neighbor_mem
    (hX : X ⊆ H) (hLower : ∀ v ∈ H \ X, 2 ≤ bareContacts G X v)
    (hA : A ⊆ H) (hADeg : ∀ v ∈ A, bareContacts G H v = 2)
    {v w : Fin 67} (hvA : v ∈ A) (hvX : v ∉ X) (hwH : w ∈ H)
    (hvw : Bare G v w) : w ∈ X := by
  apply neighbor_mem_of_full_contacts hX _ hwH hvw
  rw [hADeg v hvA]
  exact hLower v (mem_sdiff.mpr ⟨hA hvA, hvX⟩)

open Classical in
theorem sum_outside_contacts (hInd : G.IsIndepSet X) :
    (∑ v ∈ H \ X, bareContacts G X v) = ∑ v ∈ X, bareContacts G H v := by
  rw [sum_bareContacts_comm]
  apply sum_congr rfl
  intro v hv
  simp only [bareContacts]
  congr 1
  ext w
  simp only [mem_filter, mem_sdiff]
  exact ⟨fun ⟨⟨hw, _⟩, h⟩ => ⟨hw, h⟩,
    fun ⟨hw, h⟩ => ⟨⟨hw, fun hwX => hInd hv hwX h.1.ne h.1⟩, h⟩⟩

open Classical in
private theorem sum_lower {U V : Finset (Fin 67)} {f : Fin 67 → ℕ}
    (hLower : ∀ v ∈ U, 2 ≤ f v) (hV : V ⊆ U) :
    2 * V.card ≤ ∑ v ∈ V, f v := by
  simpa [Nat.mul_comm] using
    (sum_le_sum fun v hv => hLower v (hV hv) : (∑ _v ∈ V, 2) ≤ ∑ v ∈ V, f v)

open Classical in
theorem column_cap {U : Finset (Fin 67)} {f : Fin 67 → ℕ}
    (hLower : ∀ v ∈ U, 2 ≤ f v) (hSum : (∑ v ∈ U, f v) ≤ 2 * U.card + 1)
    {q : Fin 67} (hq : q ∈ U) :
    f q ≤ 3 ∧ (3 ≤ f q → ∀ r ∈ U.erase q, f r = 2) := by
  have hqSplit := sum_erase_add U f hq
  have hqCard := card_erase_of_mem hq
  have hqLower := sum_lower hLower (erase_subset _ _ : U.erase q ⊆ U)
  refine ⟨by omega, ?_⟩
  intro hq3 r hr
  have hrSplit := sum_erase_add (U.erase q) f hr
  have hrCard := card_erase_of_mem hr
  have hrLower := sum_lower hLower ((erase_subset _ _).trans (erase_subset _ _) :
    (U.erase q).erase r ⊆ U)
  have hr2 := hLower r (mem_of_mem_erase hr)
  omega

open Classical in
theorem column_eq_two {U : Finset (Fin 67)} {f : Fin 67 → ℕ}
    (hLower : ∀ v ∈ U, 2 ≤ f v) (hSum : (∑ v ∈ U, f v) ≤ 2 * U.card)
    {q : Fin 67} (hq : q ∈ U) : f q = 2 := by
  have hsplit := sum_erase_add U f hq
  have hcard := card_erase_of_mem hq
  have hrest := sum_lower hLower (erase_subset _ _ : U.erase q ⊆ U)
  have := hLower q hq
  omega

open Classical in
theorem column_exists_three {U : Finset (Fin 67)} {f : Fin 67 → ℕ}
    (hSum : 2 * U.card < ∑ v ∈ U, f v) : ∃ q ∈ U, 3 ≤ f q := by
  by_contra! h
  have hb : (∑ v ∈ U, f v) ≤ 2 * U.card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum fun v hv => Nat.le_of_lt_succ (h v hv) :
        (∑ v ∈ U, f v) ≤ ∑ _v ∈ U, 2)
  omega

end Erdos151.Order67.RankTwelveCrossing
