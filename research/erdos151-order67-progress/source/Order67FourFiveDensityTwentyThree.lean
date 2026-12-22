import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth23Certificates
import Order67TriangleFreeAtlasEightComplete
import Order67ResidualRootDensityStronger

/-! Density at order 23 from the width inequalities of a minimum-degree root. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_twenty_three_edges_ge_90 {G : SimpleGraph (Fin 23)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 90 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 23)) (fun x => G.degree x) univ_nonempty
  let S := Gᶜ.neighborFinset v
  have hS : S.card = 22 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = 22 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hLower : 5 ≤ G.degree v := by omega
  have hMin (x : Fin 23) : G.degree v ≤ G.degree x := hv x (mem_univ _)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 23))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hUpper : G.degree v ≤ 7 := by omega
  interval_cases hd : G.degree v
  · have hSide : S.card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_seventeen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 89) hG hGc v hd (fun x => by have h := hMin x; omega) hSide hE
      (by omega) atlasLevel5Rows atlasEightCover5 four_five_width_obstruction_23_degree5
  · have hSide : S.card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_sixteen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 89) hG hGc v hd (fun x => by have h := hMin x; omega) hSide hE
      (by omega) atlasLevel6Rows atlasEightCover6 four_five_width_obstruction_23_degree6
  · have hSide : S.card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible (limit := 89) hG hGc v hd (fun x => by have h := hMin x; omega) hSide hE
      (by omega) atlasLevel7Rows atlasEightCover7 four_five_width_obstruction_23_degree7

end Erdos151.Order67
