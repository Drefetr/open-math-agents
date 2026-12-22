import Order67ElevenAnchorSafeReplacement

/-! Common-neighbor witnesses for the local replacement test. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- A triangle-free set whose edges all have common-neighbor witnesses is safe. -/
theorem eleven_anchor_safe_of_witnessed_edges
    {G : SimpleGraph (Fin 67)} {J : Finset (Fin 67)}
    (hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3)
    (hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y →
      ∃ w, G.Adj w x ∧ G.Adj w y) : Safe G J := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a,b,c} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨a,b,c,hab,hac,hbc,rfl⟩
    refine hTri ?_ hclique
    intro d hd
    simp only [mem_coe, mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro x hx y hy hbare
    exact hbare.2 (hWitness x hx y hy hbare.1)

open Classical in
theorem eleven_anchor_witness_replacement_budget
    {G : SimpleGraph (Fin 67)} {I J T : Finset (Fin 67)} {a : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJsub : J ⊆ residue (G := G) I) (hTsub : T ⊆ privateGroup (G := G) I a)
    (hTri : G.CliqueFreeOn (J : Set (Fin 67)) 3)
    (hWitness : ∀ x ∈ J, ∀ y ∈ J, G.Adj x y →
      ∃ w, G.Adj w x ∧ G.Adj w y)
    (hMiss : ∀ x ∈ J, ∀ t ∈ T, ¬ G.Adj x t)
    (hBlocked : ∀ b ∈ I.erase a, ∀ x ∈ J, ∀ y ∈ J,
      G.Adj x y → ¬ (G.Adj b x ∧ G.Adj b y)) :
    J.card + T.card ≤ 3 :=
  eleven_anchor_safe_replacement_budget hNo14 hI hSize ha hJsub hTsub
    (eleven_anchor_safe_of_witnessed_edges hTri hWitness) hMiss hBlocked

end Erdos151.Order67
