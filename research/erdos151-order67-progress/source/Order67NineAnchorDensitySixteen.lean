import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Order67ResidualRootDensity

/-! The sixteen-vertex density bound and its equality case for a nine-anchor residue. -/

namespace Erdos151.Order67

open Finset SimpleGraph

/-- The checked `(4,4)` edge floors used on nonneighbors of a root. -/
def nineAnchorNonneighborEdgeFloor : Nat → Nat
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 39
  | 15 => 47
  | _ => 0

open Classical in
/-- Transfer a `(4,4)` density bound to the nonneighbors of a root. -/
theorem four_five_root_nonneighbor_edge_floor_of {n k bound : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n)
    (hCard : (Gᶜ.neighborFinset v).card = k)
    (hFloor : ∀ (B : SimpleGraph (Fin k)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → bound ≤ B.edgeFinset.card) :
    bound ≤ (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card := by
  let S := Gᶜ.neighborFinset v
  let e : Fin k ≃ S := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hCard)).symm
  let f : Fin k ↪ Fin n := e.toEmbedding.trans (Function.Embedding.subtype _)
  let B := (G.induce (S : Set (Fin n))).comap e
  let emb : B ↪g G := SimpleGraph.Embedding.comap f G
  let embc : Bᶜ ↪g Gᶜ := SimpleGraph.Embedding.complEquiv emb
  have hB : B.CliqueFree 4 := hG.comap emb.isContained
  have hBc : Bᶜ.CliqueFree 4 := by
    intro U hU
    have hMap : Gᶜ.IsNClique 4 (U.map f) := by
      refine ⟨?_, by rw [card_map, hU.2]⟩
      intro x hx y hy hne
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact embc.map_rel_iff.mpr (hU.1 hi hj (fun h => hne (congrArg f h)))
    apply hGc _ (hMap.insert (a := v) ?_)
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact (Gᶜ.mem_neighborFinset _ _).mp (e i).property
  have hIso : B ≃g G.induce (S : Set (Fin n)) := Iso.comap e _
  exact (hFloor B hB hBc).trans_eq hIso.card_edgeFinset_eq

open Classical in
theorem nine_anchor_root_nonneighbor_edge_floor {n k : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n)
    (hCard : (Gᶜ.neighborFinset v).card = k) (hLow : 11 ≤ k) (hHigh : k ≤ 15) :
    nineAnchorNonneighborEdgeFloor k ≤
      (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card := by
  apply four_five_root_nonneighbor_edge_floor_of hG hGc v hCard
  intro B _ hB hBc
  interval_cases k
  · exact residual_edges_ge_19 hB hBc
  · exact residual_twelve_edges_ge_26 hB hBc
  · exact residual_thirteen_edges_ge_33 hB hBc
  · exact residual_fourteen_edges_ge_39 hB hBc
  · exact residual_fifteen_edges_ge_47 hB hBc

/-- Summing degrees on the root neighborhood counts one root edge per
neighbor, two incidences for each internal edge, and one for each cross edge. -/
theorem nine_anchor_root_neighbor_degree_sum {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (v : Fin n) :
    let N := G.neighborFinset v
    let S := Gᶜ.neighborFinset v
    (∑ x ∈ N, G.degree x) = N.card + 2 * (G.induce (N : Set (Fin n))).edgeFinset.card +
      ∑ x ∈ N, (S.filter (G.Adj x)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  change (∑ x ∈ N, G.degree x) = N.card + 2 * (G.induce (N : Set (Fin n))).edgeFinset.card +
    ∑ x ∈ N, (S.filter (G.Adj x)).card
  calc
    _ = ∑ x ∈ N, (1 + (N.filter (G.Adj x)).card + (S.filter (G.Adj x)).card) :=
      sum_congr rfl fun x hx => residual_root_neighbor_degree G v x ((G.mem_neighborFinset _ _).mp hx)
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, residue_internal_degree_sum G N]
      simp

open Classical in
theorem nine_anchor_three_neighbor_edges_le_two {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) {v : Fin n} (hv : G.degree v = 3) :
    (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card ≤ 2 := by
  let N := G.neighborFinset v
  let B := G.induce (N : Set (Fin n))
  have hN : N.card = 3 := (G.card_neighborFinset_eq_degree v).trans hv
  have hCard : Fintype.card (N : Set (Fin n)) = 3 := by
    change Fintype.card N = 3
    simpa only [Fintype.card_coe] using hN
  have hFree : B.CliqueFree 3 := by
    apply (cliqueFree_induce_iff G _ 3).mpr
    simpa only [N, Set.univ_inter, coe_neighborFinset] using
      CliqueFreeOn.of_succ G hG.cliqueFreeOn (a := v) (Set.mem_univ v)
  have h := CliqueFree.card_edgeFinset_le (r := 2) hFree
  dsimp only at h
  norm_num [hCard] at h
  exact h

private theorem sixteen_min_degree_at_least_four {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card ≤ 32) :
    ∀ x, 4 ≤ G.degree x := by
  intro x
  by_contra! hSmall
  obtain ⟨v, _, hv⟩ := Finset.exists_min_image (univ : Finset (Fin 16)) (fun v => G.degree v) univ_nonempty
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  have hMin : ∀ y, G.degree v ≤ G.degree y := fun y => hv y (mem_univ _)
  have hDegree : G.degree v ≤ 3 := by have := hMin x; omega
  have hS : S.card = 15 - G.degree v := by
    simp [S, card_neighborFinset_eq_degree, degree_compl]
  have hFloor := nine_anchor_root_nonneighbor_edge_floor hG hGc v (k := S.card) rfl (by omega) (by omega)
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + (G.induce (N : Set (Fin 16))).edgeFinset.card +
    (G.induce (S : Set (Fin 16))).edgeFinset.card + ∑ y ∈ N, (S.filter (G.Adj y)).card at hPart
  change nineAnchorNonneighborEdgeFloor S.card ≤ (G.induce (S : Set (Fin 16))).edgeFinset.card at hFloor
  have hThree : G.degree v = 3 := by
    by_contra hNo
    have hLarge : 33 ≤ nineAnchorNonneighborEdgeFloor S.card := by
      rw [hS]
      interval_cases hD : G.degree v <;> simp [nineAnchorNonneighborEdgeFloor] at *
    omega
  have hN : N.card = 3 := (G.card_neighborFinset_eq_degree v).trans hThree
  have hSum := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ y ∈ N, G.degree y) = N.card + 2 * (G.induce (N : Set (Fin 16))).edgeFinset.card +
    ∑ y ∈ N, (S.filter (G.Adj y)).card at hSum
  have hLowSum : 9 ≤ ∑ y ∈ N, G.degree y := by
    have h := sum_le_sum (s := N) (fun y _ => hMin y)
    simpa [hThree, hN] using h
  have hCut := nine_anchor_three_neighbor_edges_le_two hG hThree
  change (G.induce (N : Set (Fin 16))).edgeFinset.card ≤ 2 at hCut
  rw [hS, hThree] at hFloor
  change 26 ≤ (G.induce (S : Set (Fin 16))).edgeFinset.card at hFloor
  omega

theorem residual_sixteen_edges_ge_32 {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 32 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hMin := sixteen_min_degree_at_least_four hG hGc (by omega)
  have h := sum_le_sum (s := (univ : Finset (Fin 16))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
  omega

theorem residual_sixteen_regular_of_edges_eq_32 {G : SimpleGraph (Fin 16)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hEdges : G.edgeFinset.card = 32) :
    G.IsRegularOfDegree 4 := by
  have hMin := sixteen_min_degree_at_least_four hG hGc hEdges.le
  have hSum : (∑ _x : Fin 16, (4 : Nat)) = ∑ x : Fin 16, G.degree x := by
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges, hEdges]
  exact fun x => ((sum_eq_sum_iff_of_le (fun y _ => hMin y)).mp hSum x (mem_univ x)).symm

end Erdos151.Order67
