import Mathlib.Tactic

/-! In a paired-hub terminal, the omitted inactive center must be the active center's mate. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset

theorem six_one_hub_pair_mate_capacity {V : Type*} [DecidableEq V]
    {A D : Finset V} {f : V → V} (hA : A.card = 4) (hD : D.card = 3)
    (hf : ∀ p ∈ A, f p ∈ D)
    (hRows : ∀ p ∈ A, ∃ z ∈ D,
      (∀ q ∈ A, q ≠ p → f q ≠ z) ∧
      (f p ≠ z → ∀ d ∈ D.erase z, (A.filter (fun q => f q = d)).card ≤ 1)) : False := by
  have hAway (p : V) (hp : p ∈ A) (z : V) (hz : z ∈ D)
      (hOmit : ∀ q ∈ A, q ≠ p → f q ≠ z)
      (hSlots : f p ≠ z → ∀ d ∈ D.erase z, (A.filter (fun q => f q = d)).card ≤ 1) :
      f p = z := by
    by_contra h
    have hMaps : ∀ q ∈ A, f q ∈ D.erase z := by
      intro q hq
      refine mem_erase.mpr ⟨?_,hf q hq⟩
      by_cases hqp : q = p
      · rwa [hqp]
      · exact hOmit q hq hqp
    have hInj : Set.InjOn f (A : Set V) := by
      intro q hq r hr he
      by_contra hqr
      have hSub : ({q,r} : Finset V) ⊆ A.filter (fun x => f x = f q) :=
        insert_subset (mem_filter.mpr ⟨hq,rfl⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hr,he.symm⟩))
      have hc := (card_le_card hSub).trans (hSlots h (f q) (hMaps q hq))
      rw [card_pair hqr] at hc
      omega
    have hc := card_le_card_of_injOn f hMaps hInj
    rw [hA,card_erase_of_mem hz,hD] at hc
    omega
  have hInj : Set.InjOn f (A : Set V) := by
    intro p hp q hq he
    by_contra hpq
    obtain ⟨z,hz,hOmit,hSlots⟩ := hRows p hp
    exact hOmit q hq (fun h => hpq h.symm) (he.symm.trans (hAway p hp z hz hOmit hSlots))
  have hc := card_le_card_of_injOn f hf hInj
  omega

#print axioms six_one_hub_pair_mate_capacity
end Erdos151.Order67.ThirteenHighThirteen