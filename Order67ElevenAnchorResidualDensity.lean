import Order67ElevenAnchorPhysicalBudget
import Order67PackingArithmetic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Elementary edge floors for the eleven-anchor residual graph. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
/-- The actual residual edge count satisfies the elementary table used by
the eleven-anchor profile scan. -/
theorem eleven_anchor_residual_edge_floor {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) :
    let R := residue (G := G) I
    elevenAnchorResidualEdgeFloor R.card ≤ (G.induce (R : Set (Fin 67))).edgeFinset.card := by
  let R := residue (G := G) I
  let B := G.induce (R : Set (Fin 67))
  let z := R.card
  let e := B.edgeFinset.card
  let f : B ↪g G := SimpleGraph.Embedding.comap (Function.Embedding.subtype _) G
  have hz : z ≤ 8 := eleven_anchor_residue_size_le_eight hG hNo14 hI hSize
  have hRC : Fintype.card (R : Set (Fin 67)) = z := by simp [z]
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
  have hBClique : B.CliqueFree 4 := hG.comap f.isContained
  have hCompDegree (v : (R : Set (Fin 67))) : Bᶜ.degree v ≤ 3 := by
    let N := Bᶜ.neighborFinset v
    have hClique : B.IsClique (N : Set (R : Set (Fin 67))) := by
      intro x hx y hy hne
      by_contra hxy
      have hvx := (Bᶜ.mem_neighborFinset _ _).mp hx
      have hvy := (Bᶜ.mem_neighborFinset _ _).mp hy
      have htri : Bᶜ.IsNClique 3 ({v,x,y} : Finset (R : Set (Fin 67))) :=
        is3Clique_iff.mpr ⟨v,x,y,hvx,hvy,(B.compl_adj _ _).mpr ⟨hne,hxy⟩,rfl⟩
      exact hFree _ htri
    have hN : N.card ≤ 3 := by
      by_contra! h
      obtain ⟨S,hS,hCard⟩ := exists_subset_card_eq (show 4 ≤ N.card by omega)
      exact hBClique S ⟨hClique.subset hS,hCard⟩
    simpa [N] using hN
  have hMin (v : (R : Set (Fin 67))) : z - 4 ≤ B.degree v := by
    have h := B.degree_compl v
    have hc := hCompDegree v
    change Bᶜ.degree v = Fintype.card (R : Set (Fin 67)) - 1 - B.degree v at h
    rw [hRC] at h
    omega
  have hDegreeSum : z * (z - 4) ≤ 2 * e := by
    have h := sum_le_sum (s := (univ : Finset (R : Set (Fin 67)))) (fun v _ => hMin v)
    simp only [sum_const, card_univ, smul_eq_mul, hRC] at h
    rw [B.sum_degrees_eq_twice_card_edges] at h
    change z * (z - 4) ≤ 2 * e
    omega
  have hComplement : Bᶜ.edgeFinset.card ≤ z * z / 4 := by
    have h := CliqueFree.card_edgeFinset_le (r := 2) hFree
    change Bᶜ.edgeFinset.card ≤ ((Fintype.card (R : Set (Fin 67)) ^ 2 -
      (Fintype.card (R : Set (Fin 67)) % 2) ^ 2) * (2 - 1)) / (2 * 2) +
      (Fintype.card (R : Set (Fin 67)) % 2).choose 2 at h
    rw [hRC] at h
    have hmod : z % 2 < 2 := Nat.mod_lt _ (by decide)
    interval_cases z <;> norm_num at * <;> omega
  have hPairCount : 2 * e + 2 * Bᶜ.edgeFinset.card = z * (z - 1) := by
    have hDegree (v : (R : Set (Fin 67))) : B.degree v + Bᶜ.degree v = z - 1 := by
      have h := B.degree_compl v
      have hle := B.degree_lt_card_verts v
      change Bᶜ.degree v = Fintype.card (R : Set (Fin 67)) - 1 - B.degree v at h
      change B.degree v < Fintype.card (R : Set (Fin 67)) at hle
      rw [hRC] at h hle
      omega
    have h := sum_congr rfl (fun v (_ : v ∈ (univ : Finset (R : Set (Fin 67)))) => hDegree v)
    simp only [sum_add_distrib, B.sum_degrees_eq_twice_card_edges, Bᶜ.sum_degrees_eq_twice_card_edges,
      sum_const, card_univ, smul_eq_mul, hRC] at h
    change 2 * e + 2 * Bᶜ.edgeFinset.card = z * (z - 1)
    exact h
  change elevenAnchorResidualEdgeFloor z ≤ e
  interval_cases z <;> norm_num [elevenAnchorResidualEdgeFloor] at * <;> omega

end Erdos151.Order67
