import Order67NineAnchorDensitySixteen

/-! Density at the smallest residual order compatible with effective sum 51. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem fifteen_degree_three_link {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hSmall : G.edgeFinset.card ≤ 26)
    (hMin : ∀ x, 3 ≤ G.degree x) {v : Fin 15} (hv : G.degree v = 3) :
    (∀ x ∈ G.neighborFinset v, G.degree x = 3) ∧
      ∃ y ∈ G.neighborFinset v, 2 ≤ ((G.neighborFinset v).filter (G.Adj y)).card := by
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let cross := ∑ x ∈ N, (S.filter (G.Adj x)).card
  let edges := (G.induce (N : Set (Fin 15))).edgeFinset.card
  have hN : N.card = 3 := (G.card_neighborFinset_eq_degree v).trans hv
  have hS : S.card = 11 := by
    change (Gᶜ.neighborFinset v).card = 11
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin, hv]
  have hOutside : 19 ≤ (G.induce (S : Set (Fin 15))).edgeFinset.card :=
    nine_anchor_root_nonneighbor_edge_floor hG hGc v hS (by decide) (by decide)
  have hEdges : edges ≤ 2 := nine_anchor_three_neighbor_edges_le_two hG hv
  have hPartition := residual_root_edge_partition G v
  change G.edgeFinset.card = G.degree v + edges + (G.induce (S : Set (Fin 15))).edgeFinset.card +
    cross at hPartition
  have hTotal := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ x ∈ N, G.degree x) = N.card + 2 * edges + cross at hTotal
  rw [hN] at hTotal
  have hLow (x : Fin 15) (_hx : x ∈ N) : 3 ≤ G.degree x := hMin x
  have hConst : (∑ x ∈ N, (3 : Nat)) = 9 := by rw [sum_const, smul_eq_mul, hN]
  have hLower := sum_le_sum hLow
  rw [hConst] at hLower
  have hExact : edges = 2 := by omega
  have hSums : (∑ x ∈ N, (3 : Nat)) = ∑ x ∈ N, G.degree x := by omega
  refine ⟨fun x hx => ((sum_eq_sum_iff_of_le hLow).mp hSums x hx).symm, ?_⟩
  by_contra! hNo
  have hUpper := sum_le_sum (s := N) (fun x hx => show (N.filter (G.Adj x)).card ≤ 1 from by
    have h := hNo x hx
    change (N.filter (G.Adj x)).card < 2 at h
    omega)
  rw [residue_internal_degree_sum, sum_const, smul_eq_mul, mul_one, hN] at hUpper
  change 2 * edges ≤ 3 at hUpper
  omega

open Classical in
theorem residual_fifteen_four_five_edges_ge_27 {G : SimpleGraph (Fin 15)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 27 ≤ G.edgeFinset.card := by
  by_contra! hLess
  have hSmall : G.edgeFinset.card ≤ 26 := by omega
  have hMin (v : Fin 15) : 3 ≤ G.degree v := by
    by_contra! hLow
    let S := Gᶜ.neighborFinset v
    have hS : S.card = 14 - G.degree v := by
      change (Gᶜ.neighborFinset v).card = 14 - G.degree v
      rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
    have hPart := residual_root_edge_partition G v
    dsimp only at hPart
    have hDegree : G.degree v ≤ 2 := by omega
    have hFloor := nine_anchor_root_nonneighbor_edge_floor hG hGc v (k := S.card) rfl (by omega) (by omega)
    rw [hS] at hFloor
    interval_cases hv : G.degree v <;> simp only [nineAnchorNonneighborEdgeFloor] at hFloor <;> omega
  have hV : ∃ v, G.degree v = 3 := by
    by_contra! hNone
    have hDeg (v : Fin 15) (_ : v ∈ univ) : 4 ≤ G.degree v := by
      have h := hMin v
      have hNe := hNone v
      omega
    have h := sum_le_sum hDeg
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
    omega
  obtain ⟨v, hv⟩ := hV
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  obtain ⟨hEach, y, hy, hYn⟩ := fifteen_degree_three_link hG hGc hSmall hMin hv
  have hYv : G.Adj v y := (G.mem_neighborFinset _ _).mp hy
  have hYDegree := hEach y hy
  change 2 ≤ (N.filter (G.Adj y)).card at hYn
  have hYCut := residual_root_neighbor_degree G v y hYv
  change G.degree y = 1 + (N.filter (G.Adj y)).card + (S.filter (G.Adj y)).card at hYCut
  have hYn' : (N.filter (G.Adj y)).card = 2 := by omega
  have hYs : (S.filter (G.Adj y)).card = 0 := by omega
  obtain ⟨x, z, hxz, hPair⟩ := card_eq_two.mp hYn'
  have hxF : x ∈ N.filter (G.Adj y) := by simp [hPair]
  have hzF : z ∈ N.filter (G.Adj y) := by simp [hPair]
  obtain ⟨hx, hyx⟩ := mem_filter.mp hxF
  obtain ⟨hz, hyz⟩ := mem_filter.mp hzF
  have hVx := (G.mem_neighborFinset _ _).mp hx
  have hVz := (G.mem_neighborFinset _ _).mp hz
  have hMiss : ¬ G.Adj x z := fun h =>
    residual_neighbor_triple_triangle_free hG hVx hYv hVz ⟨hyx.symm, h, hyz⟩
  have hN : N = {x, y, z} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (insert_subset hy (singleton_subset_iff.mpr hz)))
    simp [hxz, hyx.ne.symm, hyz.ne, N, hv, G.card_neighborFinset_eq_degree]
  have hXn : N.filter (G.Adj x) = {y} := by
    rw [hN]
    ext w
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h⟩
      · exact (G.irrefl h).elim
      · rfl
      · exact (hMiss h).elim
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), hyx.symm⟩
  have hXDegree := hEach x hx
  have hXCut := residual_root_neighbor_degree G v x hVx
  change G.degree x = 1 + (N.filter (G.Adj x)).card + (S.filter (G.Adj x)).card at hXCut
  rw [hXn, card_singleton] at hXCut
  have hXOutside : (S.filter (G.Adj x)).card = 1 := by omega
  obtain ⟨s, hs⟩ := card_pos.mp (show 0 < (S.filter (G.Adj x)).card by omega)
  obtain ⟨hsS, hxs⟩ := mem_filter.mp hs
  have hVs : ¬ G.Adj v s := ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hsS)).2
  have hYs' : ¬ G.Adj y s := by
    intro h
    have hMem : s ∈ S.filter (G.Adj y) := mem_filter.mpr ⟨hsS, h⟩
    have hPositive := card_pos.mpr ⟨s, hMem⟩
    omega
  have hNx : G.neighborFinset x = {v, y, s} := by
    symm
    apply eq_of_subset_of_card_le
      (insert_subset ((G.mem_neighborFinset _ _).mpr hVx.symm)
        (insert_subset ((G.mem_neighborFinset _ _).mpr hyx.symm)
          (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hxs))))
    have hneS := ((G.compl_adj _ _).mp ((Gᶜ.mem_neighborFinset _ _).mp hsS)).1
    have hneY : y ≠ s := fun h => hVs (h ▸ hYv)
    simp [hYv.ne, hneS, hneY, G.card_neighborFinset_eq_degree, hXDegree]
  obtain ⟨_, w, hw, hW⟩ := fifteen_degree_three_link hG hGc hSmall hMin hXDegree
  change 2 ≤ ((G.neighborFinset x).filter (G.Adj w)).card at hW
  rw [hNx] at hw hW
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with hw | hw | hw
  · subst w
    simp [filter_insert, filter_singleton, hYv, hVs] at hW
  · subst w
    simp [filter_insert, filter_singleton, hYv.symm, hYs'] at hW
  · subst w
    have hsv : ¬ G.Adj s v := fun h => hVs h.symm
    have hsy : ¬ G.Adj s y := fun h => hYs' h.symm
    simp [filter_insert, filter_singleton, hsv, hsy] at hW

end Erdos151.Order67
