import Order67ThirteenHighTwelveNoEightNineSevenLocalTenOneException

/-! An A-type marked four has exactly one singleton exterior crossing. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_marked_four_seventeen_crossings_unique_singleton
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)}
    (hH : H.card = 13) (hT4 : T.card = 4) (hTH : T ⊆ H)
    (hTind : G.IsIndepSet T)
    (hSum : (∑ x ∈ T, bareContacts G H x) = 17)
    (hCross : ∀ y ∈ H \ T, 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2) :
    ((H \ T).filter (fun y => bareContacts G T y = 1)).card = 1 := by
  let U := H \ T
  let X := U.filter (fun y => bareContacts G T y = 1)
  have hU9 : U.card = 9 := by
    change (H \ T).card = 9
    rw [card_sdiff_of_subset hTH, hH, hT4]
  have hNone : ∀ x ∈ T, bareContacts G T x = 0 := by
    intro x hx
    unfold bareContacts
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyT := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    exact (hTind hx hyT hxy.1.ne) hxy.1
  have hEq : ∀ x ∈ T, bareContacts G U x = bareContacts G H x := by
    intro x hx
    have hp := bareContacts_partition (G := G) (I := H) (H := T) x
    rw [inter_eq_right.mpr hTH, hNone x hx, add_zero] at hp
    exact hp
  have hSumU : (∑ y ∈ U, bareContacts G T y) = 17 := by
    calc
      _ = ∑ x ∈ T, bareContacts G U x := sum_bareContacts_comm U T
      _ = ∑ x ∈ T, bareContacts G H x := sum_congr rfl hEq
      _ = 17 := hSum
  have hPoint : ∀ y ∈ U, bareContacts G T y + (if y ∈ X then 1 else 0) = 2 := by
    intro y hy
    have hc := hCross y hy
    by_cases he : bareContacts G T y = 1
    . have hyX : y ∈ X := mem_filter.mpr ⟨ hy, he ⟩
      simp [hyX, he]
    . have hyX : y ∉ X := by intro hyX; exact he (mem_filter.mp hyX).2
      simp [hyX]
      omega
  have hAll := sum_congr rfl hPoint
  rw [sum_add_distrib, sum_const, smul_eq_mul, hU9, hSumU] at hAll
  have hX : (∑ y ∈ U, if y ∈ X then 1 else 0) = X.card := by
    have he : U.filter (fun y => y ∈ X) = X := by ext y; simp [X, and_assoc]
    rw [← sum_filter, he]
    simp
  rw [hX] at hAll
  change X.card = 1
  omega

#print axioms rank_twelve_marked_four_seventeen_crossings_unique_singleton
end Erdos151.Order67
