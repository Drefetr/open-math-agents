import Order67ThirteenHighTwelveNoEightTenSixNeighborTypes

/-! A tight D terminal omits at most four D highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_tight_d_terminal_omitted_d_le_four
    {G : SimpleGraph (Fin 67)} {H A P S : Finset (Fin 67)} {w : Fin 67}
    (hA : A ⊆ H) (hP : P ⊆ H) (hS : S ⊆ H) (hDisj : Disjoint A P)
    (hwP : w ∈ P) (hwS : w ∉ S)
    (hAdegree : ∀ a ∈ A, bareContacts G H a ≤ 2)
    (hPneighbors : ∀ p ∈ P, 2 ≤ bareContacts G A p)
    (hSelectedA : (S ∩ A).card = 4)
    (hCross : ∀ y ∈ H \ S, y ≠ w → bareContacts G S y = 2) :
    (P \ S).card ≤ 4 := by
  let O := P \ S
  let K := S ∩ A
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ z, hyz, hxz ⟩ => h.2 ⟨ z, hxz, hyz ⟩ ⟩
  have hOsub : O ⊆ H := fun x hx => hP (mem_sdiff.mp hx).1
  have hKeep : ∀ a ∈ A, a ∉ S → ∀ p ∈ P, Bare G a p → p ∈ S := by
    intro a ha haS p hp hap
    have haw : a ≠ w := fun he => (disjoint_left.mp hDisj ha) (he.symm ▸ hwP)
    have hCap := hAdegree a ha
    have hCrossA := hCross a (mem_sdiff.mpr ⟨ hA ha, haS ⟩) haw
    have hSub : S.filter (Bare G a) ⊆ H.filter (Bare G a) := filter_subset_filter _ hS
    have hEq : S.filter (Bare G a) = H.filter (Bare G a) := by
      apply eq_of_subset_of_card_le hSub
      change bareContacts G H a ≤ bareContacts G S a
      omega
    have hpH := hP hp
    have hpMem : p ∈ H.filter (Bare G a) := mem_filter.mpr ⟨ hpH, hap ⟩
    exact (mem_filter.mp (hEq.symm ▸ hpMem)).1
  have hEachO : ∀ p ∈ O, 2 ≤ bareContacts G K p := by
    intro p hpO
    have hpP := (mem_sdiff.mp hpO).1
    have hpS := (mem_sdiff.mp hpO).2
    have hNbr := hPneighbors p hpP
    have hSub : A.filter (Bare G p) ⊆ K.filter (Bare G p) := by
      intro a ha
      have haA := (mem_filter.mp ha).1
      have hpa := (mem_filter.mp ha).2
      have haS : a ∈ S := by
        by_contra hn
        exact hpS (hKeep a haA hn p hpP (hSym p a hpa))
      exact mem_filter.mpr ⟨ mem_inter.mpr ⟨ haS, haA ⟩, hpa ⟩
    have hh := card_le_card hSub
    change bareContacts G A p ≤ bareContacts G K p at hh
    omega
  have hLower := sum_le_sum hEachO
  rw [sum_const, smul_eq_mul] at hLower
  have hEachK : ∀ a ∈ K, bareContacts G O a ≤ 2 := by
    intro a ha
    have haA := (mem_inter.mp ha).2
    have hh := card_le_card (filter_subset_filter (Bare G a) hOsub)
    change bareContacts G O a ≤ bareContacts G H a at hh
    have hc := hAdegree a haA
    omega
  have hUpper := sum_le_sum hEachK
  rw [sum_const, smul_eq_mul] at hUpper
  have hSwap := sum_bareContacts_comm (G := G) O K
  change K.card = 4 at hSelectedA
  change O.card ≤ 4
  omega

#print axioms rank_twelve_tight_d_terminal_omitted_d_le_four
end Erdos151.Order67
