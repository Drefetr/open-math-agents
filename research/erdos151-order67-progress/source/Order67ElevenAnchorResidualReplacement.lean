import Order67ElevenAnchorWitnessReplacement

/-! Residual-only safe replacements against an eleven-anchor set. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_residual_safe_card_le_two
    {G : SimpleGraph (Fin 67)} {I J : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hJsub : J ⊆ residue (G := G) I) (hJ : Safe G J)
    (hBlocked : ∀ b ∈ I, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    J.card ≤ 2 := by
  have hSafe : Safe G (I ∪ J) := by
    apply safe_union_of_no_cross_triangle (safe_of_independent hI) hJ
    · intro b hb x hx hbare
      exact residue_misses_anchors (hJsub hx) b hb
        ⟨hbare.1.symm, fun ⟨w, hwx, hwb⟩ => hbare.2 ⟨w, hwb, hwx⟩⟩
    · intro b hb c hc x hx htri
      exact hI hb hc htri.1.ne htri.1
    · intro x hx y hy b hb htri
      exact hBlocked b hb x hx y hy htri.1 ⟨htri.2.1.symm, htri.2.2.symm⟩
  have hDisjoint : Disjoint I J := by
    apply Finset.disjoint_left.mpr
    intro x hx hxJ
    exact (mem_residue.mp (hJsub hxJ)).1 hx
  have h := hNo14 _ hSafe
  rw [card_union_of_disjoint hDisjoint, hSize] at h
  omega

end Erdos151.Order67
