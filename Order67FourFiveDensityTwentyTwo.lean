import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth22Certificates
import Order67NineAnchorDensityTwentyFour

/-! The order-22 density bound from two stronger four-four density inputs. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_twenty_two_edges_ge_82_of_four_four_density {G : SimpleGraph (Fin 22)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFourteen : ∀ (B : SimpleGraph (Fin 14)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 41 ≤ B.edgeFinset.card)
    (hFifteen : ResidualFifteenDensity49) : 82 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin 22)) (fun x => G.degree x) univ_nonempty
  let S := Gᶜ.neighborFinset v
  have hS : S.card = 21 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = 21 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hLower : 4 ≤ G.degree v := by omega
  have hMin (x : Fin 22) : G.degree v ≤ G.degree x := hv x (mem_univ _)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin 22))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hUpper : G.degree v ≤ 7 := by omega
  interval_cases hd : G.degree v
  · have hSide : S.card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_seventeen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 81) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel4Rows atlasEightCover4 four_five_width_obstruction_22_degree4
  · have hSide : S.card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_sixteen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 81) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel5Rows atlasEightCover5 four_five_width_obstruction_22_degree5
  · have hSide : S.card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun B _ => hFifteen B)
    exact four_five_root_width_budget_impossible (limit := 81) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel6Rows atlasEightCover6 four_five_width_obstruction_22_degree6
  · have hSide : S.card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun B _ => hFourteen B)
    exact four_five_root_width_budget_impossible (limit := 81) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel7Rows atlasEightCover7 four_five_width_obstruction_22_degree7

end Erdos151.Order67
