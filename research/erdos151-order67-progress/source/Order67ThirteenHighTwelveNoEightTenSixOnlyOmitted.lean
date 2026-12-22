import Order67ThirteenHighTwelveNoEightTenSixOmittedCount
import Order67HighTerminals

/-! The marked D is the only omitted D in a tight terminal. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_tight_d_terminal_only_one_omitted
    {G : SimpleGraph (Fin 67)} {H A P S : Finset (Fin 67)} {w : Fin 67}
    (hA : A ⊆ H) (hP : P ⊆ H) (hS : S ⊆ H) (hDisj : Disjoint A P)
    (hwP : w ∈ P) (hwS : w ∉ S) (hO4 : (P \ S).card ≤ 4)
    (hAdegree : ∀ a ∈ A, bareContacts G H a ≤ 2)
    (hPdegree : ∀ p ∈ P, bareContacts G H p = 4)
    (hPtypes : ∀ p ∈ P, H.filter (Bare G p) ⊆ A ∪ P)
    (hKeepW : ∀ x ∈ H, Bare G w x → x ∈ S)
    (hCross : ∀ y ∈ H \ S, y ≠ w → bareContacts G S y = 2) :
    P \ S = {w} := by
  let O := P \ S
  let D := O.erase w
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ z, hyz, hxz ⟩ => h.2 ⟨ z, hxz, hyz ⟩ ⟩
  have hwO : w ∈ O := mem_sdiff.mpr ⟨ hwP, hwS ⟩
  have hD3 : D.card ≤ 3 := by
    change (O.erase w).card ≤ 3
    rw [card_erase_of_mem hwO]
    change O.card ≤ 4 at hO4
    omega
  have hKeepA : ∀ a ∈ A, a ∉ S → ∀ p ∈ P, Bare G a p → p ∈ S := by
    intro a ha haS p hp hap
    have haw : a ≠ w := fun he => (disjoint_left.mp hDisj ha) (he.symm ▸ hwP)
    have hCap := hAdegree a ha
    have hCrossA := hCross a (mem_sdiff.mpr ⟨ hA ha, haS ⟩) haw
    have hSub : S.filter (Bare G a) ⊆ H.filter (Bare G a) := filter_subset_filter _ hS
    have hEq : S.filter (Bare G a) = H.filter (Bare G a) := by
      apply eq_of_subset_of_card_le hSub
      change bareContacts G H a ≤ bareContacts G S a
      omega
    have hpMem : p ∈ H.filter (Bare G a) := mem_filter.mpr ⟨ hP hp, hap ⟩
    exact (mem_filter.mp (hEq.symm ▸ hpMem)).1
  have hDempty : D = ∅ := by
    by_contra hn
    obtain ⟨ p, hpD, hSmall ⟩ := exists_lt_two_bare_neighbors_of_card_le_three
      (G := G) (Finset.nonempty_iff_ne_empty.mpr hn) hD3
    have hpw := ne_of_mem_erase hpD
    have hpO := mem_of_mem_erase hpD
    have hpP := (mem_sdiff.mp hpO).1
    have hpS := (mem_sdiff.mp hpO).2
    have hpH := hP hpP
    have hCrossP := hCross p (mem_sdiff.mpr ⟨ hpH, hpS ⟩) hpw
    let Q := (H.filter (Bare G p)) \ (S.filter (Bare G p))
    have hQ2 : Q.card = 2 := by
      change ((H.filter (Bare G p)) \ (S.filter (Bare G p))).card = 2
      rw [card_sdiff_of_subset (filter_subset_filter _ hS)]
      change bareContacts G H p - bareContacts G S p = 2
      rw [hPdegree p hpP, hCrossP]
    have hQsub : Q ⊆ D.filter (Bare G p) := by
      intro x hx
      obtain ⟨ hxH, hpx ⟩ := mem_filter.mp (mem_sdiff.mp hx).1
      have hxS : x ∉ S := fun hxS => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨ hxS, hpx ⟩)
      have hxw : x ≠ w := by
        intro he
        subst x
        exact hpS (hKeepW p hpH (hSym p w hpx))
      have hxAP := hPtypes p hpP (mem_filter.mpr ⟨ hxH, hpx ⟩)
      have hxP : x ∈ P := (mem_union.mp hxAP).resolve_left (fun hxA => hpS (hKeepA x hxA hxS p hpP (hSym p x hpx)))
      exact mem_filter.mpr ⟨ mem_erase.mpr ⟨ hxw, mem_sdiff.mpr ⟨ hxP, hxS ⟩ ⟩, hpx ⟩
    have hh := card_le_card hQsub
    change Q.card ≤ (D.filter (Bare G p)).card at hh
    omega
  have hSub : O ⊆ {w} := by
    intro x hx
    by_cases he : x = w
    · simp [he]
    · have hxD : x ∈ D := mem_erase.mpr ⟨ he, hx ⟩
      rw [hDempty] at hxD
      simpa using hxD
  have hOther : ({w} : Finset (Fin 67)) ⊆ O := singleton_subset_iff.mpr hwO
  change O = {w}
  exact Subset.antisymm hSub hOther

#print axioms rank_twelve_tight_d_terminal_only_one_omitted
end Erdos151.Order67
