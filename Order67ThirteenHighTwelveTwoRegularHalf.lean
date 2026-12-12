import Order67ThirteenHighTwelveAfterIsolationLowCapacity

/-! An independent half of a two-regular bare graph meets every opposite vertex twice. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem two_regular_independent_half_full_contacts
    (U S : Finset (Fin 67)) (hSub : S ⊆ U) (hU : U.card = 10) (hS : S.card = 5)
    (hInd : G.IsIndepSet S) (hReg : ∀ x ∈ U, bareContacts G U x = 2) :
    ∀ y ∈ U \ S, bareContacts G S y = 2 := by
  let O := U \ S
  have hO : O.card = 5 := by
    change (U \ S).card = 5
    rw [card_sdiff_of_subset hSub,hU,hS]
  have hZero (x : Fin 67) (hx : x ∈ S) : bareContacts G S x = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    exact hInd hx hyS hxy.1.ne hxy.1
  have hEachS (x : Fin 67) (hx : x ∈ S) : bareContacts G O x = 2 := by
    have hh := bareContacts_partition (G := G) (I := U) (H := S) x
    rw [inter_eq_right.mpr hSub,hZero x hx,hReg x (hSub hx)] at hh
    change bareContacts G O x = 2
    omega
  have hSumS : (∑ x ∈ S, bareContacts G O x) = 10 := by
    calc
      _ = ∑ _x ∈ S, (2 : ℕ) := sum_congr rfl hEachS
      _ = 10 := by simp [hS]
  have hSumO : (∑ y ∈ O, bareContacts G S y) = 10 := by
    rw [sum_bareContacts_comm O S]
    exact hSumS
  have hEachO (y : Fin 67) (hy : y ∈ O) : bareContacts G S y ≤ 2 := by
    have hyU := (mem_sdiff.mp hy).1
    have hh : bareContacts G S y ≤ bareContacts G U y :=
      card_le_card (filter_subset_filter _ hSub)
    rw [hReg y hyU] at hh
    exact hh
  have hSumEq : (∑ y ∈ O, bareContacts G S y) = ∑ _y ∈ O, (2 : ℕ) := by
    rw [hSumO]
    simp [hO]
  have hAll := (sum_eq_sum_iff_of_le hEachO).mp hSumEq
  exact hAll

#print axioms two_regular_independent_half_full_contacts
end Erdos151.Order67.AfterIsolation
