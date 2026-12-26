import GeneralWitnessRelabel
import GeneralCap14Intrinsic
import Order67G11CoreEight

namespace Erdos151.GeneralLower.Relabel
open Erdos151.General Erdos151.GeneralContactEstimates Finset
open scoped Classical

variable {n : ℕ} {Q : SimpleGraph (Fin n)}

theorem support_size (Q : SimpleGraph (Fin n)) : order Q = (Order67.G11Core.active Q).card := by
  unfold order gcount graphSupport Order67.G11Core.active
  congr 1
  ext v
  simp [Q.degree_pos_iff_mem_support, Q.mem_support]

theorem room (k : Q.CliqueFree 4) (m : Minimal Q) (low : exc Q < 16) : order Q ≤ 48 := by
  let S := Order67.G11Core.active Q
  have crit := PaidDeletion.DirectBand.critical_of_witness k (self_witness_of_minimal m)
  have degreeSum : ∑ v ∈ S, Q.degree v ≤ 2 * Q.edgeFinset.card := by
    rw [← Q.sum_degrees_eq_twice_card_edges]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have price : 2 * Q.edgeFinset.card ≤ 8 * S.card + 14 := by
    unfold exc at low
    rw [mass_size,support_size] at low
    unfold S
    omega
  have top (v) (hv : v ∈ S) : Q.degree v ≤ 40 := by
    have h : ∑ _ ∈ S.erase v, 8 ≤ ∑ u ∈ S.erase v, Q.degree u :=
      sum_le_sum fun u hu => crit.positive u (mem_of_mem_erase hu)
    rw [sum_const, smul_eq_mul] at h
    rw [← add_sum_erase S _ hv] at degreeSum
    have := card_erase_add_one hv
    omega
  have := crit.excess_density top
  rw [support_size]
  unfold S at price
  omega

end Erdos151.GeneralLower.Relabel
