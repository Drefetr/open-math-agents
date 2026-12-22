import Order67ThirteenHighThirteenPSevenPathTerminal

/-! Finite capacity step for the path-three terminal argument. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset

/-- Four selected highs cannot each contact a spoke when at least six of eight
spokes are exclusive and each remaining spoke supports at most one such high. -/
theorem path_spoke_capacity {V : Type*} [DecidableEq V]
    (C E A : Finset V) (R : V → V → Prop)
    (hEC : E ⊆ C) (hC : C.card = 8) (hE : 6 ≤ E.card)
    (hA : A.card = 4)
    (hcontact : ∀ a ∈ A, ∃ x ∈ C \ E, R a x)
    (hunique : ∀ a ∈ A, ∀ b ∈ A, ∀ x, R a x → R b x → a = b) : False := by
  classical
  have hAll : ∀ a, ∃ x, a ∈ A → x ∈ C \ E ∧ R a x := by
    intro a
    by_cases ha : a ∈ A
    · obtain ⟨x, hx, hr⟩ := hcontact a ha
      exact ⟨x, fun _ => ⟨hx, hr⟩⟩
    · by_cases hV : Nonempty V
      · obtain ⟨x⟩ := hV
        exact ⟨x, fun h => (ha h).elim⟩
      · exact False.elim (hV ⟨a⟩)
  choose f hf using hAll
  have hinj : ∀ a ∈ A, ∀ b ∈ A, f a = f b → a = b := by
    intro a ha b hb hab
    apply hunique a ha b hb (f a) ((hf a ha).2)
    simpa [hab] using (hf b hb).2
  have hbound : A.card ≤ (C \ E).card := card_le_card_of_injOn f (fun a ha => (hf a ha).1) hinj
  have hdiff : (C \ E).card = C.card - E.card := card_sdiff_of_subset hEC
  omega

#print axioms path_spoke_capacity
end Erdos151.Order67.ThirteenHighThirteen
