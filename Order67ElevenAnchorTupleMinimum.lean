import Order67ElevenAnchorTupleSearch

/-! Certified minimum cost over the finite private-tuple choices. -/

namespace Erdos151.Order67

/-- A sentinel above every possible n-mask cost represents an empty search. -/
def elevenLocalPrivateMinimum {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) : Nat :=
  ((elevenLocalPrivateChoices (n := n) rows anchor k).map
    (elevenTupleCost (z := z))).foldr min (z * n + 1)

private theorem eleven_foldr_min_le_of_mem (xs : List Nat) (cap x : Nat)
    (hx : x ∈ xs) : xs.foldr min cap ≤ x := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact Nat.min_le_left _ _
    · exact (Nat.min_le_right _ _).trans (ih hx)

theorem eleven_local_private_minimum_le_choice {z n : Nat} (rows : Fin z → Nat)
    (anchor : Fin 11 → Nat) (k : Fin 11) (xs : List Nat)
    (hx : xs ∈ elevenLocalPrivateChoices (n := n) rows anchor k) :
    elevenLocalPrivateMinimum (n := n) rows anchor k ≤ elevenTupleCost (z := z) xs := by
  apply eleven_foldr_min_le_of_mem
  exact List.mem_map.mpr ⟨xs, hx, rfl⟩

end Erdos151.Order67
