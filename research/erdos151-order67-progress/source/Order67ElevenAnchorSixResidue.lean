import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Order67ElevenAnchorPhysicalBudget

/-! At six vertices and six edges, the residue is two disjoint triangles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_six_residue_turan {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (hR : (residue (G := G) I).card = 6)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 6) :
    Nonempty ((G.induce (residue (G := G) I : Set (Fin 67)))ᶜ ≃g turanGraph 6 2) := by
  classical
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hRC : Fintype.card (R : Set (Fin 67)) = 6 := by simpa [R] using hR
  have hFree : Bᶜ.CliqueFree 3 := by
    intro S hS
    have hInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hMap : G.IsIndepSet (S.map f.toEmbedding) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hInd hu hv (fun h => hne (congrArg f h)) (f.map_rel_iff.mp hxy)
    have hSub : S.map f.toEmbedding ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact u.property
    have hc := eleven_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
    rw [card_map, hS.2] at hc
    omega
  have hDegree (x : (R : Set (Fin 67))) : Bᶜ.degree x + B.degree x = 5 := by
    have h := B.degree_compl x
    have hle := B.degree_lt_card_verts x
    change Bᶜ.degree x = Fintype.card (R : Set (Fin 67)) - 1 - B.degree x at h
    change B.degree x < Fintype.card (R : Set (Fin 67)) at hle
    rw [hRC] at h hle
    omega
  have hCount : Bᶜ.edgeFinset.card = 9 := by
    have hSum : (∑ x : (R : Set (Fin 67)), (Bᶜ.degree x + B.degree x)) = 30 := by
      simp only [hDegree, sum_const, card_univ, smul_eq_mul, hRC]
    rw [sum_add_distrib, Bᶜ.sum_degrees_eq_twice_card_edges, B.sum_degrees_eq_twice_card_edges] at hSum
    change B.edgeFinset.card = 6 at hEdges
    omega
  have hMax : Bᶜ.IsTuranMaximal 2 := by
    refine ⟨hFree, ?_⟩
    intro H _ hH
    have h := CliqueFree.card_edgeFinset_le (r := 2) hH
    change H.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 - (Fintype.card (R : Set (Fin 67)) % 2) ^ 2) *
      (2 - 1)) / (2 * 2) + (Fintype.card (R : Set (Fin 67)) % 2).choose 2 at h
    rw [hRC] at h
    simpa [hCount] using h
  have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 2)).mp hMax
  change Nonempty (Bᶜ ≃g turanGraph (Fintype.card (R : Set (Fin 67))) 2) at h
  rw [hRC] at h
  exact h

end Erdos151.Order67
