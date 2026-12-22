import Order67RamseyWalkerCount
import Order67NineAnchorDensitySixteen
import Order67NineAnchorDensityTwentyNine
import Order67TenAnchorLinkCapsRamsey

/-! Walker's edge count, with the local density estimates needed at
residue orders twenty-seven and twenty-eight. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The complementary five-clique condition bounds every independent set. -/
theorem four_five_independent_card_le_four {n : Nat} {G : SimpleGraph (Fin n)}
    (hGc : Gᶜ.CliqueFree 5) {T : Finset (Fin n)} (hT : G.IsIndepSet T) : T.card ≤ 4 := by
  by_contra! hLarge
  obtain ⟨U, hU, hCard⟩ := exists_subset_card_eq (show 5 ≤ T.card by omega)
  have h := hT.mono (coe_subset.mpr hU)
  exact hGc U ⟨by simpa only [isClique_compl] using h, hCard⟩

/-- Each vertex link satisfies the `(3,5)` Ramsey constraints. -/
theorem four_five_degree_le_thirteen {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n) : G.degree v ≤ 13 := by
  rw [← G.card_neighborFinset_eq_degree]
  apply triangleFree_independentFour_card_le_thirteen ramseyThreeFiveOnFourteen
  · intro T hT hClique
    exact hG _ (hClique.insert (a := v) fun x hx => (G.mem_neighborFinset _ _).mp (hT hx))
  · exact fun _ _ hInd => four_five_independent_card_le_four hGc hInd

open Classical in
/-- Each link vertex has internal degree at most four. -/
theorem four_five_neighbor_degree_cap {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n) {x : Fin n}
    (hx : x ∈ G.neighborFinset v) : ((G.neighborFinset v).filter (G.Adj x)).card ≤ 4 := by
  apply four_five_independent_card_le_four hGc
  intro y hy z hz _ hAdj
  obtain ⟨hyN, hxy⟩ := mem_filter.mp hy
  obtain ⟨hzN, hxz⟩ := mem_filter.mp hz
  exact residual_neighbor_triple_triangle_free hG ((G.mem_neighborFinset _ _).mp hx)
    ((G.mem_neighborFinset _ _).mp hyN) ((G.mem_neighborFinset _ _).mp hzN) ⟨hxy, hxz, hAdj⟩

open Classical in
theorem four_five_neighbor_edge_cap {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (v : Fin n) :
    (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card ≤ 2 * G.degree v := by
  let N := G.neighborFinset v
  have hPoint (x : Fin n) (hx : x ∈ N) : (N.filter (G.Adj x)).card ≤ 4 :=
    four_five_neighbor_degree_cap hG hGc v hx
  have hSum := sum_le_sum hPoint
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree] at hSum
  change (G.induce (N : Set (Fin n))).edgeFinset.card ≤ 2 * G.degree v
  omega

private def nonneighborFloor : Nat → Nat
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 39
  | 15 => 48
  | 16 => 56
  | 17 => 68
  | _ => 0

/-- The order-fifteen input strengthened beyond the ten-anchor floor. -/
def ResidualFifteenDensity48 : Prop :=
  ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 48 ≤ B.edgeFinset.card

private theorem nonneighbor_floor_checked {s : Nat} (hFifteen : ResidualFifteenDensity48)
    (hLow : 11 ≤ s) (hHigh : s ≤ 17)
    (B : SimpleGraph (Fin s)) [DecidableRel B.Adj]
    (hB : B.CliqueFree 4) (hBc : Bᶜ.CliqueFree 4) : nonneighborFloor s ≤ B.edgeFinset.card := by
  have hMin (v : Fin s) (_ : v ∈ univ) := residual_degree_at_least_order_sub_nine hB hBc v
  have hSum := sum_le_sum hMin
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, B.sum_degrees_eq_twice_card_edges] at hSum
  interval_cases s
  · exact residual_edges_ge_19 hB hBc
  · exact residual_twelve_edges_ge_26 hB hBc
  · exact residual_thirteen_edges_ge_33 hB hBc
  · exact residual_fourteen_edges_ge_39 hB hBc
  · exact hFifteen B hB hBc
  · norm_num [nonneighborFloor] at hSum ⊢
    omega
  · norm_num [nonneighborFloor] at hSum ⊢
    omega

open Classical in
/-- The two induced subgraphs account for every pair in the selected set. -/
theorem complement_induced_edges_total {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    2 * (G.induce (S : Set V)).edgeFinset.card + 2 * (Gᶜ.induce (S : Set V)).edgeFinset.card =
      S.card * (S.card - 1) := by
  have hDegree (x : V) (hx : x ∈ S) :
      (S.filter (G.Adj x)).card + (S.filter (Gᶜ.Adj x)).card = S.card - 1 := by
    have hJoin : S.filter (G.Adj x) ∪ S.filter (Gᶜ.Adj x) = S.erase x := by
      ext y
      by_cases hxy : x = y
      · subst y
        simp
      · by_cases hAdj : G.Adj x y <;> simp [compl_adj, hxy, Ne.symm hxy, hAdj]
    have hDis : Disjoint (S.filter (G.Adj x)) (S.filter (Gᶜ.Adj x)) :=
      disjoint_left.mpr fun y hy hyc => ((G.compl_adj _ _).mp (mem_filter.mp hyc).2).2 (mem_filter.mp hy).2
    rw [← card_union_of_disjoint hDis, hJoin, card_erase_of_mem hx]
  have hSum := sum_congr (rfl : S = S) hDegree
  rwa [sum_add_distrib, residue_internal_degree_sum G S, residue_internal_degree_sum Gᶜ S,
    sum_const, smul_eq_mul] at hSum

private def walkerSlope (n : Nat) : Nat := 86 - 3 * n

private def walkerOffset : Nat → Nat
  | 25 => 456
  | 26 => 524
  | 27 => 598
  | 28 => 678
  | _ => 0

open Classical in
private theorem walker_large_residue_score {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hFifteen : ResidualFifteenDensity48)
    (hLow : 25 ≤ n) (hHigh : n ≤ 28) (v : Fin n) :
    2 * (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card +
        2 * (Gᶜ.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card +
        3 * (G.degree v * Gᶜ.degree v) ≤
      walkerSlope n * G.degree v + walkerOffset n := by
  let S := Gᶜ.neighborFinset v
  have hOrder : S.card = n - 1 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = n - 1 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hUpper := four_five_degree_le_thirteen hG hGc v
  have hSmall : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hSub hInd => four_five_root_nonneighbors_independence_le_three hGc v hSub hInd)
  have hLarge : 11 ≤ S.card := by omega
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v (k := S.card) rfl
    (nonneighbor_floor_checked hFifteen hLarge hSmall)
  have hCap := four_five_neighbor_edge_cap hG hGc v
  have hComp := complement_induced_edges_total G S
  change nonneighborFloor S.card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card at hFloor
  change 2 * (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card +
      2 * (Gᶜ.induce (S : Set (Fin n))).edgeFinset.card + 3 * (G.degree v * Gᶜ.degree v) ≤ _
  rw [← Gᶜ.card_neighborFinset_eq_degree]
  change _ + 3 * (G.degree v * S.card) ≤ _
  interval_cases n <;>
    rw [hOrder] at hFloor hComp ⊢ <;>
    interval_cases hd : G.degree v <;>
    norm_num [nonneighborFloor, walkerSlope, walkerOffset] at hFloor hComp ⊢ <;>
    omega

private theorem walker_large_residue_density {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hFifteen : ResidualFifteenDensity48)
    (hLow : 25 ≤ n) (hHigh : n ≤ 28) :
    n * (n - 1) * (n - 2) ≤ walkerSlope n * (2 * G.edgeFinset.card) + n * walkerOffset n := by
  have h := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun v _ => walker_large_residue_score hG hGc hFifteen hLow hHigh v)
  rwa [walker_triangle_and_contact_identity, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h

theorem residual_twenty_five_edges_ge_110_of_fifteen_density {G : SimpleGraph (Fin 25)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity48) : 110 ≤ G.edgeFinset.card := by
  have h := walker_large_residue_density hG hGc hFifteen (by decide) (by decide)
  norm_num [walkerSlope, walkerOffset] at h
  omega

theorem residual_twenty_six_edges_ge_124_of_fifteen_density {G : SimpleGraph (Fin 26)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity48) : 124 ≤ G.edgeFinset.card := by
  have h := walker_large_residue_density hG hGc hFifteen (by decide) (by decide)
  norm_num [walkerSlope, walkerOffset] at h
  omega

theorem residual_twenty_seven_edges_ge_141_of_fifteen_density {G : SimpleGraph (Fin 27)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity48) : 141 ≤ G.edgeFinset.card := by
  have h := walker_large_residue_density hG hGc hFifteen (by decide) (by decide)
  norm_num [walkerSlope, walkerOffset] at h
  omega

theorem residual_twenty_eight_edges_ge_168_of_fifteen_density {G : SimpleGraph (Fin 28)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity48) : 168 ≤ G.edgeFinset.card := by
  have h := walker_large_residue_density hG hGc hFifteen (by decide) (by decide)
  norm_num [walkerSlope, walkerOffset] at h
  omega

end Erdos151.Order67
