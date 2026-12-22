import Order67NineAnchorSeventeenLargeLink

/-! Carry a triangle-free twelve-set through the relabeling of the actual residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem nine_anchor_seventeen_effective_ge_52_of_triangle_free_exclusion
    (hExclude : ∀ (B : SimpleGraph (Fin 17)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 5 → B.edgeFinset.card ≤ 42 →
      ∀ Q : Finset (Fin 17), Q.card = 12 → B.CliqueFreeOn (Q : Set (Fin 17)) 3 → False)
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hOrder : (residue (G := G) I).card = 17) :
    52 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! hEff
  have hEff' : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51 := by omega
  have hEdges := nine_anchor_seventeen_effective_fifty_one_edges_le_42 hG hNo14 hI hLocal hSize hOrder hEff'
  obtain ⟨Q, hQR, hQCard, hQFree⟩ := nine_anchor_seventeen_effective51_triangle_free_twelve hG hNo14 hI hLocal hSize hOrder hEff'
  obtain ⟨B, hB, hBc, ⟨iso⟩⟩ := nine_anchor_actual_residue_iso hG hNo14 hI hSize hOrder
  let R := residue (G := G) I
  let e : Q ↪ R := ⟨fun q => ⟨q.val, hQR q.property⟩,
    fun _ _ h => Subtype.ext (congrArg (fun r : R => r.val) h)⟩
  let f : Q ↪ Fin 17 := e.trans iso.symm.toEquiv.toEmbedding
  let g : Fin 17 ↪ Fin 67 := iso.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  have hMap (q : Q) : g (f q) = q.val := by simp [f, g, e] <;> rfl
  let T : Finset (Fin 17) := univ.map f
  have hCard : T.card = 12 := by simpa [T] using hQCard
  have hTri : B.CliqueFreeOn (T : Set (Fin 17)) 3 := by
    have hQFreeOn := (cliqueFree_induce_iff G (Q : Set (Fin 67)) 3).mp hQFree
    intro W hW hClique
    apply hQFreeOn (t := W.map g)
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hx
      obtain ⟨q, _, rfl⟩ := mem_map.mp (hW hj)
      rw [hMap]
      exact q.property
    · refine ⟨?_, by rw [card_map, hClique.2]⟩
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact iso.map_rel_iff.mpr (hClique.1 hi hj (fun h => hne (congrArg g h)))
  exact hExclude B hB hBc (iso.card_edgeFinset_eq.trans_le hEdges) T hCard hTri

end Erdos151.Order67
