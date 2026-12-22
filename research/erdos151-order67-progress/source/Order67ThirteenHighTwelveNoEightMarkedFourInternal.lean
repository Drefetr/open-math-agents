import Order67ThirteenHighTwelveNoEightNineSevenTenMarkedFour
import Order67HighTerminals

/-! Pair-class rigidity for a marked four-high configuration. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
/-- If an omitted high has at least three omitted bare neighbors, every one
of those neighbors has at most two omitted bare neighbors. -/
theorem rank_twelve_marked_four_large_internal_neighbors_small
    {G : SimpleGraph (Fin 67)} {T U : Finset (Fin 67)} {a x y : Fin 67}
    (hT : T.card = 4) (haT : a ∈ T)
    (hCross : ∀ z ∈ U, bareContacts G T z = 2)
    (haCap : bareContacts G U a ≤ 2)
    (hxU : x ∈ U) (hyU : y ∈ U) (hxy : Bare G x y)
    (hxLarge : 3 ≤ bareContacts G U x) :
    bareContacts G U y ≤ 2 := by
  let N : Fin 67 → Finset (Fin 67) := fun z => T.filter (Bare G z)
  let A := U.filter (Bare G a)
  let X := U.filter (Bare G x)
  have hSym : ∀ p q, Bare G p q → Bare G q p := by
    intro p q h
    exact ⟨ h.1.symm, fun ⟨ z, hq, hp ⟩ => h.2 ⟨ z, hp, hq ⟩ ⟩
  have hNcard : ∀ z ∈ U, (N z).card = 2 := by
    intro z hz
    exact hCross z hz
  have hNsub : ∀ z, N z ⊆ T := fun z => filter_subset _ _
  have hComplement : ∀ p ∈ U, ∀ q ∈ U, Bare G p q → N p = T \ N q := by
    intro p hp q hq hpq
    have hd : Disjoint (N p) (N q) := by
      apply Finset.disjoint_left.mpr
      intro z hzp hzq
      have hpz := (mem_filter.mp hzp).2
      have hqz := (mem_filter.mp hzq).2
      exact hpq.2 ⟨ z, hpz.1.symm, hqz.1.symm ⟩
    have hu : N p ∪ N q = T := by
      apply eq_of_subset_of_card_le (union_subset (hNsub p) (hNsub q))
      rw [card_union_of_disjoint hd, hNcard p hp, hNcard q hq, hT]
    ext z
    simp only [mem_sdiff]
    constructor
    . intro hz
      exact ⟨ hNsub p hz, fun h => (Finset.disjoint_left.mp hd hz) h ⟩
    . intro hz
      have hzUnion : z ∈ N p ∪ N q := hu.symm ▸ hz.1
      rcases mem_union.mp hzUnion with h | h
      . exact h
      . exact False.elim (hz.2 h)
  have hXnot : ¬ X ⊆ A := by
    intro hs
    have hc := card_le_card hs
    change bareContacts G U x ≤ bareContacts G U a at hc
    omega
  obtain ⟨ z, hzX, hzNot ⟩ := not_subset.mp hXnot
  have hzU := (mem_filter.mp hzX).1
  have hxz := (mem_filter.mp hzX).2
  have haNot : a ∉ N z := by
    intro hn
    have hza := (mem_filter.mp hn).2
    exact hzNot (mem_filter.mpr ⟨ hzU, hSym z a hza ⟩)
  have haNx : a ∈ N x := by
    rw [hComplement x hxU z hzU hxz]
    exact mem_sdiff.mpr ⟨ haT, haNot ⟩
  have hSubset : U.filter (Bare G y) ⊆ A := by
    intro w hw
    have hwU := (mem_filter.mp hw).1
    have hyw := (mem_filter.mp hw).2
    have heq : N w = N x := by
      rw [hComplement w hwU y hyU (hSym y w hyw), hComplement x hxU y hyU hxy]
    have haw : a ∈ N w := heq.symm ▸ haNx
    have hwa := (mem_filter.mp haw).2
    exact mem_filter.mpr ⟨ hwU, hSym w a hwa ⟩
  have hc := card_le_card hSubset
  change bareContacts G U y ≤ bareContacts G U a at hc
  omega

#print axioms rank_twelve_marked_four_large_internal_neighbors_small
end Erdos151.Order67
