import Order67NineAnchorLargeDensity

/-! The stronger order-fifteen input supplies the order-24 floor of 98. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The strengthened order-fifteen input for the order-24 calculation. -/
def ResidualFifteenDensity49 : Prop :=
  ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 49 ≤ B.edgeFinset.card

private def nonneighborFloorTwentyFour : Nat → Nat
  | 10 => 14
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 39
  | 15 => 49
  | 16 => 56
  | 17 => 68
  | _ => 0

private theorem nonneighbor_floor_twenty_four_checked {s : Nat}
    (hFifteen : ResidualFifteenDensity49) (hLow : 10 ≤ s) (hHigh : s ≤ 17)
    (B : SimpleGraph (Fin s)) [DecidableRel B.Adj]
    (hB : B.CliqueFree 4) (hBc : Bᶜ.CliqueFree 4) : nonneighborFloorTwentyFour s ≤ B.edgeFinset.card := by
  have hMin (v : Fin s) (_ : v ∈ univ) := residual_degree_at_least_order_sub_nine hB hBc v
  have hSum := sum_le_sum hMin
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, B.sum_degrees_eq_twice_card_edges] at hSum
  interval_cases s
  · exact residual_edges_ge_14_of_order_ten hB hBc
  · exact residual_edges_ge_19 hB hBc
  · exact residual_twelve_edges_ge_26 hB hBc
  · exact residual_thirteen_edges_ge_33 hB hBc
  · exact residual_fourteen_edges_ge_39 hB hBc
  · exact hFifteen B hB hBc
  · norm_num [nonneighborFloorTwentyFour] at hSum ⊢
    omega
  · norm_num [nonneighborFloorTwentyFour] at hSum ⊢
    omega

open Classical in
private theorem seven_neighbor_mantel {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) {v : Fin 24} (hv : G.degree v = 7) :
    (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card ≤ 12 := by
  let N := G.neighborFinset v
  have hTri : (G.induce (N : Set (Fin 24))).CliqueFree 3 := by
    apply (cliqueFree_induce_iff G (N : Set (Fin 24)) 3).mpr
    intro T hT hClique
    exact hG _ (hClique.insert (a := v) fun x hx => (G.mem_neighborFinset _ _).mp (hT hx))
  have hCard : Fintype.card (N : Set (Fin 24)) = 7 := by
    calc
      Fintype.card (N : Set (Fin 24)) = Fintype.card N := Fintype.card_congr (Equiv.refl _)
      _ = N.card := Fintype.card_coe N
      _ = 7 := (G.card_neighborFinset_eq_degree v).trans hv
  have h := CliqueFree.card_edgeFinset_le (r := 2) hTri
  dsimp only at h
  norm_num [hCard] at h
  exact h

open Classical in
private theorem walker_score_twenty_four {G : SimpleGraph (Fin 24)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hFifteen : ResidualFifteenDensity49)
    (v : Fin 24) :
    2 * (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card +
        2 * (Gᶜ.induce (Gᶜ.neighborFinset v : Set (Fin 24))).edgeFinset.card +
        3 * (G.degree v * Gᶜ.degree v) ≤ 16 * G.degree v + 376 := by
  let S := Gᶜ.neighborFinset v
  have hOrder : S.card = 23 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = 23 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hUpper := four_five_degree_le_thirteen hG hGc v
  have hSmall : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hLarge : 10 ≤ S.card := by omega
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v (k := S.card) rfl
    (nonneighbor_floor_twenty_four_checked hFifteen hLarge hSmall)
  have hCap := four_five_neighbor_edge_cap hG hGc v
  have hCapSeven := seven_neighbor_mantel hG (v := v)
  have hComp := complement_induced_edges_total G S
  change nonneighborFloorTwentyFour S.card ≤ (G.induce (S : Set (Fin 24))).edgeFinset.card at hFloor
  rw [← Gᶜ.card_neighborFinset_eq_degree]
  change 2 * (G.induce (G.neighborFinset v : Set (Fin 24))).edgeFinset.card +
    2 * (Gᶜ.induce (S : Set (Fin 24))).edgeFinset.card + 3 * (G.degree v * S.card) ≤ _
  rw [hOrder] at hFloor hComp ⊢
  interval_cases hd : G.degree v <;> norm_num [nonneighborFloorTwentyFour] at hFloor hComp hCapSeven ⊢ <;> omega

theorem residual_twenty_four_edges_ge_98_of_fifteen_density49 {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity49) : 98 ≤ G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin 24))) (fun v _ => walker_score_twenty_four hG hGc hFifteen v)
  rw [walker_triangle_and_contact_identity, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
  norm_num at h
  omega

end Erdos151.Order67
