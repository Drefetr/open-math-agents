import Order67FourFiveRootWidthDensity
import Order67FourFiveWidth19Certificates
import Order67FourFiveWidth20Certificates
import Order67FourFiveWidth21Certificates
import Order67ResidualRootDensityStronger

/-! The weaker density inputs that suffice with the additional size-two cost. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem minimum_four_five_root {n : Nat} (hn : 0 < n) {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) :
    ∃ v : Fin n, (∀ x, G.degree v ≤ G.degree x) ∧
      (Gᶜ.neighborFinset v).card = n - 1 - G.degree v ∧
      (Gᶜ.neighborFinset v).card ≤ 17 ∧ n * G.degree v ≤ 2 * G.edgeFinset.card := by
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin n)) (fun x => G.degree x)
    ⟨⟨0, hn⟩, mem_univ _⟩
  let S := Gᶜ.neighborFinset v
  have hS : S.card = n - 1 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = n - 1 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hSize : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hMin (x : Fin n) : G.degree v ≤ G.degree x := hv x (mem_univ _)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  exact ⟨v, hMin, hS, hSize, hTotal⟩

open Classical in
private theorem root_degree_add_nonneighbor_edges_le {n : Nat} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (v : Fin n) :
    G.degree v + (G.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card ≤ G.edgeFinset.card := by
  have h := residual_root_edge_partition G v
  dsimp only at h
  omega

open Classical in
theorem residual_nineteen_edges_ge_56 {G : SimpleGraph (Fin 19)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 56 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, hMin, hS, hSize, hTotal⟩ := minimum_four_five_root (by decide) hG hGc
  have hLower : 1 ≤ G.degree v := by omega
  have hUpper : G.degree v ≤ 5 := by omega
  interval_cases hd : G.degree v
  · have hSide : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_seventeen_coarse_floor)
    have hPart := root_degree_add_nonneighbor_edges_le G v
    omega
  · have hSide : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_sixteen_coarse_floor)
    have hPart := root_degree_add_nonneighbor_edges_le G v
    omega
  · have hSide : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible (limit := 55) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel3Rows atlasEightCover3 four_five_width_obstruction_19_degree3
  · have hSide : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fourteen_edges_ge_39)
    exact four_five_root_width_budget_impossible (limit := 55) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel4Rows atlasEightCover4 four_five_width_obstruction_19_degree4
  · have hSide : (Gᶜ.neighborFinset v).card = 13 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_thirteen_edges_ge_33)
    exact four_five_root_width_budget_impossible (limit := 55) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel5Rows atlasEightCover5 four_five_width_obstruction_19_degree5

open Classical in
theorem residual_twenty_edges_ge_63 {G : SimpleGraph (Fin 20)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 63 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, hMin, hS, hSize, hTotal⟩ := minimum_four_five_root (by decide) hG hGc
  have hLower : 2 ≤ G.degree v := by omega
  have hUpper : G.degree v ≤ 6 := by omega
  interval_cases hd : G.degree v
  · have hSide : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_seventeen_coarse_floor)
    have hPart := root_degree_add_nonneighbor_edges_le G v
    omega
  · have hSide : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_sixteen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 62) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel3Rows atlasEightCover3 four_five_width_obstruction_20_degree3
  · have hSide : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible (limit := 62) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel4Rows atlasEightCover4 four_five_width_obstruction_20_degree4
  · have hSide : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fourteen_edges_ge_39)
    exact four_five_root_width_budget_impossible (limit := 62) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel5Rows atlasEightCover5 four_five_width_obstruction_20_degree5
  · have hSide : (Gᶜ.neighborFinset v).card = 13 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_thirteen_edges_ge_33)
    exact four_five_root_width_budget_impossible (limit := 62) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel6Rows atlasEightCover6 four_five_width_obstruction_20_degree6

open Classical in
theorem residual_twenty_one_edges_ge_72_of_fourteen_density {G : SimpleGraph (Fin 21)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFourteen : ∀ (B : SimpleGraph (Fin 14)) [DecidableRel B.Adj],
      B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 41 ≤ B.edgeFinset.card) : 72 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  obtain ⟨v, hMin, hS, hSize, hTotal⟩ := minimum_four_five_root (by decide) hG hGc
  have hLower : 3 ≤ G.degree v := by omega
  have hUpper : G.degree v ≤ 6 := by omega
  interval_cases hd : G.degree v
  · have hSide : (Gᶜ.neighborFinset v).card = 17 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_seventeen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 71) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel3Rows atlasEightCover3 four_five_width_obstruction_21_degree3
  · have hSide : (Gᶜ.neighborFinset v).card = 16 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => four_four_sixteen_coarse_floor)
    exact four_five_root_width_budget_impossible (limit := 71) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel4Rows atlasEightCover4 four_five_width_obstruction_21_degree4
  · have hSide : (Gᶜ.neighborFinset v).card = 15 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun _ _ => residual_fifteen_edges_ge_48)
    exact four_five_root_width_budget_impossible (limit := 71) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel5Rows atlasEightCover5 four_five_width_obstruction_21_degree5
  · have hSide : (Gᶜ.neighborFinset v).card = 14 := by omega
    have hE := four_five_root_nonneighbor_edge_floor_of hG hGc v hSide (fun B _ => hFourteen B)
    exact four_five_root_width_budget_impossible (limit := 71) hG hGc v hd (fun x => by have h := hMin x; omega)
      hSide hE (by omega) atlasLevel6Rows atlasEightCover6 four_five_width_obstruction_21_degree6

end Erdos151.Order67
