import Order67NineAnchorLargeDensity

/-! A seventeen-vertex (4,4) graph has degree eight and adjacent codegree three. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem four_four_neighbor_degree_cap {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin n) {x : Fin n}
    (hx : x ∈ G.neighborFinset v) : ((G.neighborFinset v).filter (G.Adj x)).card ≤ 3 := by
  let common := (G.neighborFinset v).filter (G.Adj x)
  change common.card ≤ 3
  by_contra! h
  obtain ⟨S, hS, hCard⟩ := exists_subset_card_eq (show 4 ≤ common.card by omega)
  have hInd : G.IsIndepSet S := by
    intro y hy z hz _ hAdj
    obtain ⟨hyN, hxy⟩ := mem_filter.mp (hS hy)
    obtain ⟨hzN, hxz⟩ := mem_filter.mp (hS hz)
    exact residual_neighbor_triple_triangle_free hG ((G.mem_neighborFinset _ _).mp hx)
      ((G.mem_neighborFinset _ _).mp hyN) ((G.mem_neighborFinset _ _).mp hzN) ⟨hxy, hxz, hAdj⟩
  exact hGc S ⟨by simpa only [isClique_compl] using hInd, hCard⟩

theorem four_four_seventeen_degree_eq_eight {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 17) : G.degree v = 8 := by
  have hMin := residual_degree_at_least_order_sub_nine hG hGc v
  have hMax := residual_degree_at_least_order_sub_nine (G := Gᶜ) hGc
    (by simpa only [compl_compl] using hG) v
  rw [G.degree_compl, Fintype.card_fin] at hMax
  omega

open Classical in
private theorem four_four_seventeen_neighbor_edges_le_twelve {G : SimpleGraph (Fin 17)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (v : Fin 17) :
    (G.induce (G.neighborFinset v : Set (Fin 17))).edgeFinset.card ≤ 12 := by
  have h := sum_le_sum (fun _ hx => four_four_neighbor_degree_cap hG hGc v hx)
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree,
    four_four_seventeen_degree_eq_eight hG hGc] at h
  omega

open Classical in
theorem four_four_seventeen_adjacent_codegree_eq_three {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x : Fin 17} (hx : G.Adj v x) :
    ((G.neighborFinset v).filter (G.Adj x)).card = 3 := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let eN := (G.induce (N : Set (Fin 17))).edgeFinset.card
  let eS := (G.induce (S : Set (Fin 17))).edgeFinset.card
  let eC := (Gᶜ.induce (S : Set (Fin 17))).edgeFinset.card
  let cut := ∑ y ∈ N, (S.filter (G.Adj y)).card
  have hD := four_four_seventeen_degree_eq_eight hG hGc
  have hDc := four_four_seventeen_degree_eq_eight (G := Gᶜ) hGc (by simpa only [compl_compl] using hG)
  have hN : N.card = 8 := (G.card_neighborFinset_eq_degree v).trans (hD v)
  have hS : S.card = 8 := (Gᶜ.card_neighborFinset_eq_degree v).trans (hDc v)
  have hTotal := G.sum_degrees_eq_twice_card_edges
  simp only [hD, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hTotal
  have hNear := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ y ∈ N, G.degree y) = N.card + 2 * eN + cut at hNear
  simp only [hD, sum_const, smul_eq_mul, hN] at hNear
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + eN + eS + cut at hPart
  rw [hD] at hPart
  have hComp := complement_induced_edges_total G S
  change 2 * eS + 2 * eC = S.card * (S.card - 1) at hComp
  rw [hS] at hComp
  have hUpperN : eN ≤ 12 := four_four_seventeen_neighbor_edges_le_twelve hG hGc v
  have hUpperC : eC ≤ 12 :=
    four_four_seventeen_neighbor_edges_le_twelve (G := Gᶜ) hGc (by simpa only [compl_compl] using hG) v
  have hExact : eN = 12 := by omega
  let deg (y : Fin 17) := (N.filter (G.Adj y)).card
  have hPoint (y : Fin 17) (hy : y ∈ N) : deg y ≤ 3 := four_four_neighbor_degree_cap hG hGc v hy
  have hSum : (∑ y ∈ N, deg y) = ∑ _y ∈ N, (3 : Nat) := by
    change (∑ y ∈ N, (N.filter (G.Adj y)).card) = _
    rw [residue_internal_degree_sum, sum_const, smul_eq_mul, hN]
    change 2 * eN = 8 * 3
    rw [hExact]
  exact (sum_eq_sum_iff_of_le hPoint).mp hSum x ((G.mem_neighborFinset _ _).mpr hx)

open Classical in
theorem four_four_seventeen_adjacent_common_misses_card {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) {v x : Fin 17} (hx : G.Adj v x) :
    (univ \ (G.neighborFinset v ∪ G.neighborFinset x)).card = 4 := by
  have hCodeg := four_four_seventeen_adjacent_codegree_eq_three hG hGc hx
  have hInter : (G.neighborFinset v).filter (G.Adj x) = G.neighborFinset v ∩ G.neighborFinset x := by
    ext j
    simp [G.mem_neighborFinset]
  rw [hInter] at hCodeg
  have hSum := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset x)
  rw [hCodeg, G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree,
    four_four_seventeen_degree_eq_eight hG hGc, four_four_seventeen_degree_eq_eight hG hGc] at hSum
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  omega

end Erdos151.Order67
