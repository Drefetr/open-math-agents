import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Order67TenAnchorResidueBudget

/-! At nine vertices and nine edges, the residue is three disjoint triangles. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem ten_anchor_nine_residue_turan {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 10)
    (hR : (residue (G := G) I).card = 9)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 9) :
    Nonempty ((G.induce (residue (G := G) I : Set (Fin 67)))ᶜ ≃g turanGraph 9 3) := by
  classical
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hRC : Fintype.card (R : Set (Fin 67)) = 9 := by simpa [R] using hR
  have hFree : Bᶜ.CliqueFree 4 := by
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
    have hc := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hMap
    rw [card_map, hS.2] at hc
    omega
  have hDegree (x : (R : Set (Fin 67))) : Bᶜ.degree x + B.degree x = 8 := by
    have h := B.degree_compl x
    have hle := B.degree_lt_card_verts x
    change Bᶜ.degree x = Fintype.card (R : Set (Fin 67)) - 1 - B.degree x at h
    change B.degree x < Fintype.card (R : Set (Fin 67)) at hle
    rw [hRC] at h hle
    omega
  have hCount : Bᶜ.edgeFinset.card = 27 := by
    have hSum : (∑ x : (R : Set (Fin 67)), (Bᶜ.degree x + B.degree x)) = 72 := by
      simp only [hDegree, sum_const, card_univ, smul_eq_mul, hRC]
    rw [sum_add_distrib, Bᶜ.sum_degrees_eq_twice_card_edges, B.sum_degrees_eq_twice_card_edges] at hSum
    change B.edgeFinset.card = 9 at hEdges
    omega
  have hMax : Bᶜ.IsTuranMaximal 3 := by
    refine ⟨hFree, ?_⟩
    intro H _ hH
    have h := CliqueFree.card_edgeFinset_le (r := 3) hH
    change H.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 - (Fintype.card (R : Set (Fin 67)) % 3) ^ 2) *
      (3 - 1)) / (2 * 3) + (Fintype.card (R : Set (Fin 67)) % 3).choose 2 at h
    rw [hRC] at h
    simpa [hCount] using h
  have h := (isTuranMaximal_iff_nonempty_iso_turanGraph (by decide : 0 < 3)).mp hMax
  change Nonempty (Bᶜ ≃g turanGraph (Fintype.card (R : Set (Fin 67))) 3) at h
  rw [hRC] at h
  exact h

end Erdos151.Order67
