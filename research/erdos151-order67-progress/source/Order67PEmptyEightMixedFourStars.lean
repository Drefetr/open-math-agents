import Order67PEmptyEightMixedLeafTerminal

/-! Exact leaf-terminal consequence for the isolate-free four-double-star profile. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph

/-- In the `2,2,2,2,0` profile, the terminal at a leaf selects all six
eight-spoke leaves outside its parent pair. Thus these six leaves contribute
at most two bare contacts to any low vertex. -/
theorem four_star_terminal_outside_pair_contact_bound
    {G : SimpleGraph (Fin 67)} {L A : Finset (Fin 67)}
    (P : Fin 4 → Finset (Fin 67))
    (_hPairSub : ∀ i, P i ⊆ L)
    (_hPairCard : ∀ i, (P i).card = 2)
    (_hPairDisjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (_hCover : ∀ x ∈ L, ∃! i : Fin 4, x ∈ P i)
    (hTerminal : ∀ i : Fin 4, ∃ S : Finset (Fin 67),
      L \ P i ⊆ S ∧ ∀ y ∈ A, bareContacts G S y ≤ 2) :
    ∀ i : Fin 4, ∀ y ∈ A, bareContacts G (L \ P i) y ≤ 2 := by
  classical
  intro i y hy
  obtain ⟨S, hSelect, hBound⟩ := hTerminal i
  have hSub : ((L \ P i).filter (Bare G y)) ⊆ S.filter (Bare G y) := by
    intro x hx
    obtain ⟨hxLP, hxy⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hSelect hxLP, hxy⟩
  change ((L \ P i).filter (Bare G y)).card ≤ 2
  exact (card_le_card hSub).trans (hBound y hy)

#print axioms four_star_terminal_outside_pair_contact_bound

end Erdos151.Order67.ThirteenHighThirteen
