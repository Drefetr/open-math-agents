import Order67OrdinaryEnlargement
import Order67RetainedBudget

/-! Retained-low charges with the weights of old high neighbors. -/

namespace Erdos151.Order67

open Finset
open scoped BigOperators Classical

/-- Lost old highs cost four units each in the charge bound. Consequently
an old high contributes its deficit capped at four even if it is lost.
Selected highs outside the old family contribute their full deficits. -/
theorem bare_retained_charge_lower_of_enlargement
    {n : ℕ} {G : SimpleGraph (Fin n)}
    {I H M old : Finset (Fin n)} {m : Fin n} {floor k : ℕ}
    (hI : G.IsIndepSet I) (hM : M ⊆ H) (hmH : m ∈ H) (hmI : m ∉ I)
    (hChain : EnlargementChain (univ.filter (Bare G m)) I k)
    (hOld : old ⊆ H.filter (Bare G m))
    (hLow : ∀ x ∈ I \ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ I ∩ H, bareContacts G (univ \ H) x ≤ 8)
    (hFloor : floor ≤ ∑ j ∈ univ \ I, min (bareContacts G I j) 2) :
    (floor : ℤ) + 3 * (bareContacts G (univ \ H) m : ℤ) +
        ((∑ q ∈ old, min 4 (8 - bareContacts G (univ \ H) q) : ℕ) : ℤ) +
        ((∑ q ∈ (I ∩ H) \ old, (8 - bareContacts G (univ \ H) q) : ℕ) : ℤ) +
        ((∑ j ∈ (H \ (M ∪ I)).erase m, (2 - bareContacts G (I ∩ H) j) : ℕ) : ℤ) ≤
      5 * (I.card : ℤ) + (bareContacts G H m : ℤ) + 5 * (k : ℤ) +
        2 * (H.card : ℤ) + bareRetainedCharge G H M I m := by
  classical
  let B := univ.filter (Bare G m)
  let lost := ((B ∩ H) \ I).card
  let deficit (q : Fin n) := 8 - bareContacts G (univ \ H) q
  have hHighSet : B ∩ H = H.filter (Bare G m) := by
    ext q
    simp [B, and_comm]
  have hLowSet : B \ H = (univ \ H).filter (Bare G m) := by
    ext q
    simp [B, and_comm]
  have hRetained : (B \ H) ∩ I = bareRetainedLows G H I m := by
    ext q
    simp only [B, bareRetainedLows, mem_filter, mem_inter, mem_sdiff, mem_univ, true_and]
    tauto
  have hDisj : Disjoint (B ∩ H) (B \ H) := by
    exact disjoint_left.mpr fun _ hi ho => (mem_sdiff.mp ho).2 (mem_inter.mp hi).2
  have hC := enlargement_chain_retains_lows hChain
    (show B ∩ H ⊆ B from inter_subset_left) (show B \ H ⊆ B from sdiff_subset) hDisj
  rw [hRetained, hLowSet] at hC
  change bareContacts G (univ \ H) m - (k - lost) ≤ (bareRetainedLows G H I m).card at hC
  have hLostSub : (B ∩ H) \ I ⊆ B \ I := by
    intro q hq
    obtain ⟨hqH, hqI⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨(mem_inter.mp hqH).1, hqI⟩
  have hLost : lost ≤ k :=
    (card_le_card hLostSub).trans (enlargement_chain_bounds hChain).2.1
  have hLowCount : bareContacts G (univ \ H) m + lost ≤
      (bareRetainedLows G H I m).card + k := by omega
  have hH := enlargement_chain_high_count (H := H) hChain
  change (I ∩ H).card + lost ≤ (B ∩ H).card + 2 * k at hH
  rw [hHighSet] at hH
  change (I ∩ H).card + lost ≤ bareContacts G H m + 2 * k at hH
  have hOldSub : old ⊆ B ∩ H := by simpa only [hHighSet] using hOld
  have hOldLostSub : old \ I ⊆ (B ∩ H) \ I := by
    intro q hq
    obtain ⟨hqOld, hqI⟩ := mem_sdiff.mp hq
    exact mem_sdiff.mpr ⟨hOldSub hqOld, hqI⟩
  have hOldLost : (∑ q ∈ old \ I, min 4 (deficit q)) ≤ 4 * lost := by
    calc
      _ ≤ ∑ _q ∈ old \ I, (4 : ℕ) := sum_le_sum fun _ _ => min_le_left _ _
      _ = 4 * (old \ I).card := by simp [Nat.mul_comm]
      _ ≤ _ := Nat.mul_le_mul_left 4 (card_le_card hOldLostSub)
  have hOldKept : (∑ q ∈ old ∩ I, min 4 (deficit q)) ≤ ∑ q ∈ old ∩ I, deficit q :=
    sum_le_sum fun _ _ => min_le_right _ _
  have hOldParts := sum_sdiff (f := fun q => min 4 (deficit q))
    (show old ∩ I ⊆ old from inter_subset_left)
  have hDiff : old \ (old ∩ I) = old \ I := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hDiff] at hOldParts
  have hKept : old ∩ I = (I ∩ H) ∩ old := by
    ext q
    simp only [mem_inter]
    have hIn : q ∈ old → q ∈ H := fun h => (mem_inter.mp (hOldSub h)).2
    tauto
  have hParts := sum_sdiff (f := deficit)
    (show (I ∩ H) ∩ old ⊆ I ∩ H from inter_subset_left)
  have hNew : (I ∩ H) \ ((I ∩ H) ∩ old) = (I ∩ H) \ old := by
    ext q
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hNew, ← hKept] at hParts
  have hWeight : (∑ q ∈ old, min 4 (deficit q)) + (∑ q ∈ (I ∩ H) \ old, deficit q) ≤
      4 * lost + ∑ q ∈ I ∩ H, deficit q := by omega
  have hCharge := bare_retained_charge_lower_with_unmarked_shortage hI hM hmH hmI hLow hSpokes hFloor
  change _ + ((∑ q ∈ I ∩ H, deficit q : ℕ) : ℤ) + _ ≤ _ at hCharge
  change _ + ((∑ q ∈ old, min 4 (deficit q) : ℕ) : ℤ) +
    ((∑ q ∈ (I ∩ H) \ old, deficit q : ℕ) : ℤ) + _ ≤ _
  omega

/-- Charge each weighted old high once for each bare neighbor in the marked family. -/
theorem sum_bare_weighted_old_highs {n : ℕ} {G : SimpleGraph (Fin n)}
    (M P : Finset (Fin n)) (weight : Fin n → ℕ) :
    (∑ m ∈ M, ∑ q ∈ P.filter (Bare G m), weight q) =
      ∑ q ∈ P, bareContacts G M q * weight q := by
  classical
  have hSymm (m q : Fin n) : Bare G m q ↔ Bare G q m := by
    constructor <;> intro h <;>
      exact ⟨h.1.symm, fun ⟨z, hz1, hz2⟩ => h.2 ⟨z, hz2, hz1⟩⟩
  calc
    _ = ∑ q ∈ P, ∑ m ∈ M, if Bare G q m then weight q else 0 := by
      simp only [sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => sum_congr rfl fun m _ => ?_
      simp [hSymm m q]
    _ = _ := by
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_filter]
      simp [bareContacts, Nat.mul_comm]

/-- The aggregate retained-low budget charges old weights by bare degree
in the marked family and keeps every additional charge. -/
theorem bare_weighted_retained_budget {n : ℕ} {G : SimpleGraph (Fin n)}
    {H M P : Finset (Fin n)} (I : Fin n → Finset (Fin n)) (base : Fin n → ℤ)
    (weight extra : Fin n → ℕ) (hM : M ⊆ H) (hI : ∀ m ∈ M, G.IsIndepSet (I m))
    (hCharge : ∀ m ∈ M, base m + ((∑ q ∈ P.filter (Bare G m), weight q : ℕ) : ℤ) +
      (extra m : ℤ) ≤ bareRetainedCharge G H M (I m) m) :
    (∑ m ∈ M, base m) + (∑ q ∈ P, (bareContacts G M q : ℤ) * (weight q : ℤ)) +
      (∑ m ∈ M, (extra m : ℤ)) ≤ 2 * ((n - H.card : ℕ) : ℤ) := by
  have hSum := sum_le_sum hCharge
  rw [sum_add_distrib, sum_add_distrib] at hSum
  have hWeight : (∑ m ∈ M, ((∑ q ∈ P.filter (Bare G m), weight q : ℕ) : ℤ)) =
      ∑ q ∈ P, (bareContacts G M q : ℤ) * (weight q : ℤ) := by
    exact_mod_cast sum_bare_weighted_old_highs (G := G) M P weight
  rw [hWeight] at hSum
  exact hSum.trans (sum_bareRetainedCharge_le I hM hI)

end Erdos151.Order67
