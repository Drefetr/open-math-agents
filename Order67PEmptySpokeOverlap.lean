import Order67ThirteenHighThirteenPEmptyCounting

/-! Finite allocation behind the discarded-spoke overlap inequality. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset

/-- Assign each common high to a discarded spoke. If that spoke has capacity
one plus its excess, the common highs and retained spokes fit in the original
spoke set plus the total excess. -/
theorem discarded_spoke_allocation_bound {A B : Type*} [DecidableEq A] [DecidableEq B]
    (common : Finset A) (spokes retained : Finset B) (witness : A → B)
    (excess : B → ℕ) (hRetained : retained ⊆ spokes)
    (hWitness : ∀ x ∈ common, witness x ∈ spokes \ retained)
    (hCapacity : ∀ y ∈ spokes \ retained,
      (common.filter fun x => witness x = y).card ≤ 1 + excess y) :
    common.card + retained.card ≤ spokes.card + ∑ y ∈ spokes, excess y := by
  classical
  let lost := spokes \ retained
  have hCount : common.card = ∑ y ∈ lost, (common.filter fun x => witness x = y).card :=
    card_eq_sum_card_fiberwise hWitness
  have hCap : common.card ≤ lost.card + ∑ y ∈ lost, excess y := by
    rw [hCount]
    have h := sum_le_sum hCapacity
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa using h
  have hPart := card_sdiff_add_card_inter spokes retained
  rw [inter_eq_right.mpr hRetained] at hPart
  change lost.card + retained.card = spokes.card at hPart
  have hExcess : (∑ y ∈ lost, excess y) ≤ ∑ y ∈ spokes, excess y :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset (by intros; omega)
  omega

open Classical in
/-- A source contact reserves one place in each discarded spoke's bare row;
all assigned common highs consume the remaining places. -/
theorem discarded_spoke_fibre_capacity {n : ℕ} {G : SimpleGraph (Fin n)}
    {I common C retained : Finset (Fin n)} {u : Fin n} (witness : Fin n → Fin n)
    (huI : u ∈ I) (hCommon : common ⊆ I.erase u)
    (hCentre : ∀ y ∈ C, Bare G y u)
    (hContact : ∀ x ∈ common, Bare G (witness x) x) :
    ∀ y ∈ C \ retained,
      (common.filter fun x => witness x = y).card ≤ 1 + (bareContacts G I y - 2) := by
  intro y hy
  let N := I.filter (Bare G y)
  have huN : u ∈ N := mem_filter.mpr ⟨huI, hCentre y (mem_sdiff.mp hy).1⟩
  have hSub : (common.filter fun x => witness x = y) ⊆ N.erase u := by
    intro x hx
    have hxCommon := (mem_filter.mp hx).1
    have hxu := hCommon hxCommon
    have hbare := hContact x hxCommon
    rw [(mem_filter.mp hx).2] at hbare
    exact mem_erase.mpr ⟨(mem_erase.mp hxu).1,
      mem_filter.mpr ⟨(mem_erase.mp hxu).2, hbare⟩⟩
  have hc := card_le_card hSub
  rw [card_erase_of_mem huN] at hc
  change (common.filter fun x => witness x = y).card ≤ 1 + (N.card - 2)
  have hpos : 1 ≤ N.card := card_pos.mpr ⟨u, huN⟩
  omega

/-- The overlap inequality after constructing a bare-contact witness for each
common selected high other than the centre. -/
open Classical in
theorem discarded_spoke_overlap_of_witness {n : ℕ} {G : SimpleGraph (Fin n)}
    {I J U C : Finset (Fin n)} {u : Fin n} (witness : Fin n → Fin n)
    (huI : u ∈ I) (huU : u ∈ U) (huJ : u ∉ J)
    (hCentre : ∀ y ∈ C, Bare G y u)
    (hWitness : ∀ x ∈ (I ∩ U) ∩ (J ∩ U), witness x ∈ C \ (C ∩ J))
    (hContact : ∀ x ∈ (I ∩ U) ∩ (J ∩ U), Bare G (witness x) x) :
    (I ∩ U).card + (J ∩ U).card + (C ∩ J).card ≤
      U.card + C.card + ∑ y ∈ C, (bareContacts G I y - 2) := by
  let common := (I ∩ U) ∩ (J ∩ U)
  have hCommon : common ⊆ I.erase u := by
    intro x hx
    have hxI := (mem_inter.mp (mem_inter.mp hx).1).1
    have hxJ := (mem_inter.mp (mem_inter.mp hx).2).1
    exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ), hxI⟩
  have hCap := discarded_spoke_fibre_capacity witness huI hCommon hCentre hContact
  have hAlloc := discarded_spoke_allocation_bound common C (C ∩ J) witness
    (fun y => bareContacts G I y - 2) inter_subset_left hWitness hCap
  have hUnion : (I ∩ U) ∪ (J ∩ U) ⊆ U := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · exact (mem_inter.mp hx).2
    · exact (mem_inter.mp hx).2
  have hUnionCard := card_le_card hUnion
  have hCard := card_union_add_card_inter (I ∩ U) (J ∩ U)
  change ((I ∩ U) ∪ (J ∩ U)).card + common.card =
    (I ∩ U).card + (J ∩ U).card at hCard
  omega

#print axioms discarded_spoke_overlap_of_witness
#print axioms discarded_spoke_fibre_capacity
#print axioms discarded_spoke_allocation_bound
end Erdos151.Order67.ThirteenHighThirteen
