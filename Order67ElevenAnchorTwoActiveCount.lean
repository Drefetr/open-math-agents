import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Tactic

/-! A bound for a covered set when nine out of eleven links are empty. -/

namespace Erdos151.Order67

open Finset

theorem two_active_links_card_le_four {α β : Type*} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (R : Finset β) (p : α → Nat) (L U : α → Finset β)
    (hSize : I.card = 11) (hNine : (I.filter fun a => p a = 3).card = 9)
    (hTwo : ∃ b ∈ I, p b = 2)
    (hUnique : ∀ a ∈ I, (U a).card ≤ 2)
    (hOnly : ∀ x ∈ R, ∀ a ∈ I, (∀ t ∈ I, x ∈ L t → t = a) → x ∈ U a)
    (hCap : ∀ a ∈ I, p a = 2 → (L a).card ≤ 2)
    (hEmpty : ∀ a ∈ I, p a = 3 → (L a).card = 0) : R.card ≤ 4 := by
  classical
  let N := I.filter fun a => ¬ p a = 3
  have hSplit := card_filter_add_card_filter_not (s := I) (fun a => p a = 3)
  change (I.filter fun a => p a = 3).card + N.card = I.card at hSplit
  have hN : N.card = 2 := by omega
  obtain ⟨b, hb, hbTwo⟩ := hTwo
  have hbN : b ∈ N := mem_filter.mpr ⟨hb, by omega⟩
  have he : (N.erase b).card = 1 := by rw [card_erase_of_mem hbN, hN]
  obtain ⟨a, ha⟩ := card_eq_one.mp he
  have haN : a ∈ N := by
    apply mem_of_mem_erase (a := b)
    rw [ha]
    exact mem_singleton_self _
  have haI : a ∈ I := (mem_filter.mp haN).1
  have hCover : R ⊆ U a ∪ L b := by
    intro x hx
    by_cases hxb : x ∈ L b
    · exact mem_union_right _ hxb
    apply mem_union_left
    apply hOnly x hx a haI
    intro t ht hxt
    have htb : t ≠ b := fun e => hxb (e ▸ hxt)
    have htp : p t ≠ 3 := by
      intro h3
      have := hEmpty t ht h3
      have hp := card_pos.mpr ⟨x, hxt⟩
      omega
    have htN : t ∈ N := mem_filter.mpr ⟨ht, htp⟩
    have htE : t ∈ N.erase b := mem_erase.mpr ⟨htb, htN⟩
    rwa [ha, mem_singleton] at htE
  have hU := hUnique a haI
  have hB := hCap b hb hbTwo
  exact (card_le_card hCover).trans ((card_union_le _ _).trans (by omega))

end Erdos151.Order67
