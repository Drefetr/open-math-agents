import Order67ThirteenHighTwelveTwoRegularHalf
import Order67ThirteenHighTwelvePositiveActualRow

/-! Capacity and equality for an independent subset of any two-regular ambient bare graph. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem regular_support_count {G : SimpleGraph (Fin 67)} {U S : Finset (Fin 67)}
    (hSub : S ⊆ U) (hInd : G.IsIndepSet S) (hReg : ∀ x ∈ U, bareContacts G U x = 2) :
    2*S.card ≤ U.card ∧
    (2*S.card = U.card → ∀ y ∈ U \ S, bareContacts G S y = 2) := by
  let O := U \ S
  have hZero (x : Fin 67) (hx : x ∈ S) : bareContacts G S x = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun y hy =>
      hInd hx (mem_filter.mp hy).1 (mem_filter.mp hy).2.1.ne (mem_filter.mp hy).2.1)
  have hEach (x : Fin 67) (hx : x ∈ S) : bareContacts G O x = 2 := by
    have hh := bareContacts_partition (G := G) (I := U) (H := S) x
    rw [inter_eq_right.mpr hSub,hZero x hx,hReg x (hSub hx)] at hh
    exact (Nat.add_zero _).symm.trans hh
  have hSum : (∑ y ∈ O, bareContacts G S y) = S.card * 2 := by
    rw [sum_bareContacts_comm O S,sum_congr rfl hEach,sum_const,smul_eq_mul]
  have hCap (y : Fin 67) (hy : y ∈ O) : bareContacts G S y ≤ 2 :=
    (card_le_card (filter_subset_filter (Bare G y) hSub)).trans_eq (hReg y (mem_sdiff.mp hy).1)
  have hRaw := sum_le_sum hCap
  rw [hSum,sum_const,smul_eq_mul] at hRaw
  have hSize : O.card + S.card = U.card := card_sdiff_add_card_eq_card hSub
  refine ⟨by omega,fun he => ?_⟩
  apply (sum_eq_sum_iff_of_le hCap).mp
  rw [hSum,sum_const,smul_eq_mul]
  omega

#print axioms regular_support_count
end Erdos151.Order67.AfterIsolation
