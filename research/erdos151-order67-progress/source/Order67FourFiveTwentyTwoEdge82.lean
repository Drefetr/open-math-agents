import Order67FourFiveTwentyTwoEdge82Roots
import Order67FourFiveDensityTwentyTwo
import Order67NineAnchorUntouchedDensity

/-! Degree-seven neighborhood counts exclude an 82-edge (4,5) graph on 22 vertices. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem residual_twenty_two_edges_ge_83 {G : SimpleGraph (Fin 22)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 83 ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hFloor := residual_twenty_two_edges_ge_82_of_four_four_density hG hGc
    (fun _ _ => residual_fourteen_edges_ge_41)
    (fun _ _ hB hBc => (by decide : 49 ≤ 50).trans (residual_fifteen_edges_ge_50 hB hBc))
  have hE : G.edgeFinset.card = 82 := by omega
  have hMin := four_five_twenty_two_edge82_min_degree hG hGc hE.le
  let H := (univ : Finset (Fin 22)).filter fun x => 8 ≤ G.degree x
  let L := univ \ H
  have hDis : Disjoint H L := Finset.disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hy).2 hx
  have hUnion : H ∪ L = univ := union_sdiff_of_subset (subset_univ H)
  have hCount : H.card + L.card = 22 := by
    rw [← card_union_of_disjoint hDis, hUnion, card_univ, Fintype.card_fin]
  have hHigh (x : Fin 22) (hx : x ∈ H) : 8 ≤ G.degree x := (mem_filter.mp hx).2
  have hLow (x : Fin 22) (hx : x ∈ L) : G.degree x = 7 := by
    have h := hMin x
    by_contra! hne
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _, by omega⟩)
  have hLtotal : (∑ x ∈ L, G.degree x) = 7 * L.card := by
    rw [sum_congr rfl hLow, sum_const, smul_eq_mul, Nat.mul_comm]
  have hTotal := G.sum_degrees_eq_twice_card_edges
  rw [← hUnion, sum_union hDis, hLtotal, hE] at hTotal
  have hHtotal : (∑ x ∈ H, G.degree x) = 7 * H.card + 10 := by omega
  have hNear {x : Fin 22} (hx : x ∈ L) :
      ∑ y ∈ G.neighborFinset x, G.degree y ≤ 50 :=
    four_five_twenty_two_edge82_neighbor_degree_sum hG hGc hE.le (hLow x hx)
  have hNeighborUpper {x y : Fin 22} (hx : x ∈ L) (hxy : G.Adj x y) : G.degree y ≤ 8 := by
    let N := G.neighborFinset x
    have hy : y ∈ N := (G.mem_neighborFinset _ _).mpr hxy
    have hN : N.card = 7 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    have hOthers := sum_le_sum (s := N.erase y) (fun z _ => hMin z)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hy, hN] at hOthers
    have hSplit := sum_erase_add (s := N) (fun z => G.degree z) hy
    have h := hNear hx
    change (∑ z ∈ N, G.degree z) ≤ 50 at h
    omega
  have hTop (x : Fin 22) (hx : x ∈ H) : G.degree x = 8 := by
    have h := hHigh x hx
    by_contra! hne
    have hRest := sum_le_sum (s := H.erase x) (fun y hy => hHigh y (mem_of_mem_erase hy))
    rw [sum_const, smul_eq_mul, card_erase_of_mem hx] at hRest
    have hSplit := sum_erase_add (s := H) (fun y => G.degree y) hx
    have hFew : H.card ≤ 9 := by omega
    have hSubset : G.neighborFinset x ⊆ H.erase x := by
      intro y hy
      have hxy := (G.mem_neighborFinset _ _).mp hy
      refine mem_erase.mpr ⟨hxy.ne.symm, ?_⟩
      by_contra hY
      have hYLow : y ∈ L := mem_sdiff.mpr ⟨mem_univ _, hY⟩
      have := hNeighborUpper hYLow hxy.symm
      omega
    have hCard := card_le_card hSubset
    rw [G.card_neighborFinset_eq_degree, card_erase_of_mem hx] at hCard
    omega
  have hHCard : H.card = 10 := by
    rw [sum_congr rfl hTop, sum_const, smul_eq_mul] at hHtotal
    omega
  have hLCard : L.card = 12 := by omega
  have hCross (x : Fin 22) (hx : x ∈ L) : (H.filter (G.Adj x)).card ≤ 1 := by
    let N := G.neighborFinset x
    have hDegree (y : Fin 22) (_hy : y ∈ N) : G.degree y = 7 + if y ∈ H then 1 else 0 := by
      by_cases h : y ∈ H
      · simp [h, hTop y h]
      · simp [h, hLow y (mem_sdiff.mpr ⟨mem_univ _, h⟩)]
    have hEq : (N.filter fun y => y ∈ H) = H.filter (G.Adj x) := by
      ext y
      simp [N, G.mem_neighborFinset, and_comm]
    have h := hNear hx
    change (∑ z ∈ N, G.degree z) ≤ 50 at h
    rw [sum_congr rfl hDegree, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
      hEq, sum_const, smul_eq_mul] at h
    have hN : N.card = 7 := (G.card_neighborFinset_eq_degree x).trans (hLow x hx)
    omega
  have hCrossSum := sum_le_sum hCross
  rw [sum_const, smul_eq_mul, hLCard] at hCrossSum
  have hSplit (x : Fin 22) (hx : x ∈ L) :
      G.degree x = (H.filter (G.Adj x)).card + (L.filter (G.Adj x)).card := by
    have hEq : G.neighborFinset x = (univ : Finset (Fin 22)).filter (G.Adj x) := by
      ext y
      simp [G.mem_neighborFinset]
    rw [← G.card_neighborFinset_eq_degree, hEq, ← hUnion, filter_union,
      card_union_of_disjoint (hDis.mono (filter_subset _ _) (filter_subset _ _))]
  have hLedger := sum_congr (rfl : L = L) hSplit
  rw [hLtotal, hLCard, sum_add_distrib, residue_internal_degree_sum] at hLedger
  have hPart := residue_induced_edge_partition (G := G) (R := (univ : Finset (Fin 22))) (subset_univ H)
  change (G.induce (↑(univ : Finset (Fin 22)) : Set (Fin 22))).edgeFinset.card =
    (G.induce (H : Set (Fin 22))).edgeFinset.card + (G.induce (L : Set (Fin 22))).edgeFinset.card +
    ∑ x ∈ L, (H.filter (G.Adj x)).card at hPart
  let univIso : (G.induce ((univ : Finset (Fin 22)) : Set (Fin 22))) ≃g G :=
    ⟨⟨Subtype.val, fun x => ⟨x, mem_univ x⟩, fun x => Subtype.eta _ _, fun _ => rfl⟩, Iff.rfl⟩
  rw [univIso.card_edgeFinset_eq, hE] at hPart
  have hHFree : (G.induce (H : Set (Fin 22))).CliqueFree 4 :=
    (cliqueFree_induce_iff G _ _).mpr (fun C _ hC => hG C hC)
  have hTuran := CliqueFree.card_edgeFinset_le (r := 3) hHFree
  dsimp only at hTuran
  have hCard : Fintype.card (H : Set (Fin 22)) = 10 := (Fintype.card_coe H).trans hHCard
  rw [hCard] at hTuran
  change (G.induce (H : Set (Fin 22))).edgeFinset.card ≤ 33 at hTuran
  omega

end Erdos151.Order67
