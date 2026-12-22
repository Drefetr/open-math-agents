import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace Erdos151.Order61

/-- If every omitted vertex belongs to some other deletion piece outside its
omissions, the union is covered by the pieces with their omissions removed. -/
theorem card_biUnion_add_sum_omitted_le {ι V : Type*} [DecidableEq V]
    (indices : Finset ι) (deletions omitted : ι → Finset V)
    (hsubset : ∀ i ∈ indices, omitted i ⊆ deletions i)
    (hcover : ∀ i ∈ indices, ∀ v ∈ omitted i,
      ∃ j ∈ indices, v ∈ deletions j ∧ v ∉ omitted j) :
    (indices.biUnion deletions).card + (∑ i ∈ indices, (omitted i).card) ≤
      ∑ i ∈ indices, (deletions i).card := by
  have hunion : indices.biUnion deletions =
      indices.biUnion (fun i => deletions i \ omitted i) := by
    ext v
    simp only [Finset.mem_biUnion, Finset.mem_sdiff]
    constructor
    · rintro ⟨i, hi, hd⟩
      by_cases ho : v ∈ omitted i
      · exact hcover i hi v ho
      · exact ⟨i, hi, hd, ho⟩
    · rintro ⟨i, hi, hd, _⟩
      exact ⟨i, hi, hd⟩
  rw [hunion]
  calc
    _ ≤ (∑ i ∈ indices, (deletions i \ omitted i).card) +
        (∑ i ∈ indices, (omitted i).card) :=
      Nat.add_le_add_right Finset.card_biUnion_le _
    _ = ∑ i ∈ indices, (deletions i).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i hi => Finset.card_sdiff_add_card_eq_card (hsubset i hi)

/-- Under the overlap and per-leaf bounds of the order-61 star argument, the
center and the three leaves delete at most 25 vertices. A 33-vertex remainder
would require 28 deletions. -/
theorem star_deletion_card_le {ι V : Type*} [DecidableEq V]
    (leaves : Finset ι) (center : Finset V) (deletions omitted : ι → Finset V)
    (hleaves : leaves.card = 3) (hcenter : center.card ≤ 13)
    (hsubset : ∀ i ∈ leaves, omitted i ⊆ deletions i)
    (hcover : ∀ i ∈ leaves, ∀ v ∈ omitted i,
      ∃ j ∈ leaves, v ∈ deletions j ∧ v ∉ omitted j)
    (hleaf : ∀ i ∈ leaves, (deletions i).card ≤ 4 + (omitted i).card) :
    (center ∪ leaves.biUnion deletions).card ≤ 25 := by
  have hcovered := card_biUnion_add_sum_omitted_le leaves deletions omitted hsubset hcover
  have hsum : (∑ i ∈ leaves, (deletions i).card) ≤
      12 + ∑ i ∈ leaves, (omitted i).card := by
    calc
      _ ≤ ∑ i ∈ leaves, (4 + (omitted i).card) := Finset.sum_le_sum hleaf
      _ = _ := by rw [Finset.sum_add_distrib]; simp [hleaves]
  have hunion := Finset.card_union_le center (leaves.biUnion deletions)
  omega

end Erdos151.Order61
