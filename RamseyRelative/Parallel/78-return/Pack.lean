import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Union

/-!
# Packing by ordered deletion rows

The relation on row indices is directed. A later index must avoid every
earlier row. A longest list on T covers T. After one row has been dropped,
two points covered only by that row would extend the list unless each lies
in the other's row. All remaining points of T contribute to row overlap.
-/

namespace Erdos151.Return78

open Finset
variable {V : Type*} [DecidableEq V]

private theorem countOn {P W : Finset V} (h : P ⊆ W) :
    (∑ v ∈ W, if v ∈ P then 1 else 0) = P.card := by
  rw [sum_ite_mem W P (fun _ => 1), inter_eq_right.mpr h, ← card_eq_sum_ones]

/-- If C covers the exclusive points of T then row overlap pays for T outside C. -/
private theorem countRows {T S C : Finset V} {U : V → Finset V}
    (hcover : T ⊆ S.biUnion U) (hCT : C ⊆ T)
    (hexcl : ∀ i ∈ S, ∀ v ∈ T, (∀ j ∈ S, j ≠ i → v ∉ U j) → v ∈ C) :
    T.card + (S.biUnion U).card ≤ C.card + ∑ i ∈ S, (U i).card := by
  let W := S.biUnion U
  have point (v : V) (hv : v ∈ W) :
      (if v ∈ T then 1 else 0) + 1 ≤
        (if v ∈ C then 1 else 0) + ∑ i ∈ S, if v ∈ U i then 1 else 0 := by
    obtain ⟨i, hi, hvi⟩ := mem_biUnion.mp hv
    let f := fun j => if v ∈ U j then 1 else 0
    have one : 1 ≤ ∑ j ∈ S, f j := by
      simpa only [f, if_pos hvi] using
        (single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hi)
    by_cases ht : v ∈ T
    · by_cases hc : v ∈ C
      · rw [if_pos ht, if_pos hc]
        exact Nat.add_le_add_left one 1
      have existsOther : ∃ j ∈ S, j ≠ i ∧ v ∈ U j := by
        by_contra h
        exact hc (hexcl i hi v ht fun j hj hne hjv => h ⟨j, hj, hne, hjv⟩)
      obtain ⟨j, hj, hji, hvj⟩ := existsOther
      have sub : ({j, i} : Finset V) ⊆ S := insert_subset hj (singleton_subset_iff.mpr hi)
      have two := sum_le_sum_of_subset (f := f) sub
      rw [sum_pair hji] at two
      rw [if_pos ht, if_neg hc, zero_add]
      simpa only [f, if_pos hvj, if_pos hvi] using two
    · rw [if_neg ht, zero_add]
      exact one.trans (Nat.le_add_left _ _)
  have total := sum_le_sum point
  rw [sum_add_distrib, sum_add_distrib, countOn hcover, ← card_eq_sum_ones,
    countOn (hCT.trans hcover), sum_comm] at total
  have final : (∑ i ∈ S, ∑ v ∈ W, if v ∈ U i then 1 else 0) =
      ∑ i ∈ S, (U i).card :=
    sum_congr rfl fun i hi => countOn fun _ hv => mem_biUnion.mpr ⟨i, hi, hv⟩
  rw [final] at total
  exact total

/-- A longest ordered list bounds the population with an allowance for
each mutually covering clique. The sum and union use the full rows,
which may include points outside T. -/
theorem ordered_packing {T : Finset V} {U : V → Finset V} {r : ℕ} {L : List V}
    (root : ∀ x ∈ T, x ∈ U x)
    (inside : ∀ x ∈ L, x ∈ T)
    (avoids : L.Pairwise (fun x y => y ∉ U x))
    (longest : ∀ J : List V, (∀ x ∈ J, x ∈ T) →
      J.Pairwise (fun x y => y ∉ U x) → J.length ≤ L.length)
    (clique : ∀ P : Finset V, P ⊆ T →
      (∀ x ∈ P, ∀ y ∈ P, x ≠ y → y ∈ U x) → P.card ≤ r) :
    T.card + (L.toFinset.biUnion U).card ≤
      r * L.length + ∑ i ∈ L.toFinset, (U i).card := by
  have nd : L.Nodup := by
    apply List.Pairwise.imp_of_mem _ avoids
    intro x y hx _ hxy e
    subst y
    exact hxy (root x (inside x hx))
  have cover : T ⊆ L.toFinset.biUnion U := by
    intro v hv
    by_contra h
    have extra := longest (L ++ [v]) (by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact inside z hz
      · simpa [List.mem_singleton.mp hz] using hv)
      (List.pairwise_append.mpr ⟨avoids, List.pairwise_singleton _ _, by
        intro i hi z hz
        obtain rfl := List.mem_singleton.mp hz
        exact fun hzi => h (mem_biUnion.mpr ⟨i, List.mem_toFinset.mpr hi, hzi⟩)⟩)
    simp at extra
  let P := fun i => T.filter fun v => ∀ j ∈ L.toFinset, j ≠ i → v ∉ U j
  have psub (i) : P i ⊆ T := filter_subset _ _
  have pr (i : V) (hi : i ∈ L.toFinset) : (P i).card ≤ r := by
    apply clique _ (psub i)
    intro x hx y hy _
    by_contra hxy
    have extra := longest (L.erase i ++ [x, y]) (by
      intro z hz
      rcases List.mem_append.mp hz with hz | hz
      · exact inside z (List.erase_subset hz)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact psub i hx
        · exact psub i hy)
      (List.pairwise_append.mpr ⟨avoids.erase i, by simp [hxy], by
        intro j hj z hz
        obtain ⟨hne, hj⟩ := nd.mem_erase_iff.mp hj
        have hz' : z ∈ P i := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl
          · exact hx
          · exact hy
        exact (mem_filter.mp hz').2 j (List.mem_toFinset.mpr hj) hne⟩)
    rw [List.length_append, List.length_erase_of_mem (List.mem_toFinset.mp hi)] at extra
    simp only [List.length_cons, List.length_nil] at extra
    omega
  let C := L.toFinset.biUnion P
  have sub : C ⊆ T := by
    intro v hv
    obtain ⟨i, _, hvi⟩ := mem_biUnion.mp hv
    exact psub i hvi
  have size : C.card ≤ r * L.length := by
    have b := sum_le_card_nsmul L.toFinset (fun i => (P i).card) r pr
    rw [List.toFinset_card_of_nodup nd, Nat.nsmul_eq_mul, Nat.mul_comm] at b
    exact card_biUnion_le.trans b
  have result := countRows cover sub fun i hi _ hv hp =>
    mem_biUnion.mpr ⟨i, hi, mem_filter.mpr ⟨hv, hp⟩⟩
  exact result.trans (Nat.add_le_add_right size _)

#print axioms ordered_packing

end Erdos151.Return78
