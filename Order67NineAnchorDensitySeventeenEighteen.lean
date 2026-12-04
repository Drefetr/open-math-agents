import Order67NineAnchorDensitySixteen

/-! Small-residue edge floors from the minimum-degree cut. -/
namespace Erdos151.Order67

open Finset SimpleGraph

private def coarseFourFourFloor : Nat → Nat
  | 13 => 33
  | 14 => 39
  | 15 => 47
  | 16 => 56
  | 17 => 68
  | _ => 0

private theorem coarse_four_four_floor {s : Nat} (hLow : 13 ≤ s) (hHigh : s ≤ 17)
    (G : SimpleGraph (Fin s)) [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) :
    coarseFourFourFloor s ≤ G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset (Fin s)))
    (fun v _ => residual_degree_at_least_order_sub_nine hG hGc v)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h
  interval_cases s
  · exact residual_thirteen_edges_ge_33 hG hGc
  · exact residual_fourteen_edges_ge_39 hG hGc
  · exact residual_fifteen_edges_ge_47 hG hGc
  · norm_num [coarseFourFourFloor] at h ⊢
    omega
  · norm_num [coarseFourFourFloor] at h ⊢
    omega

open Classical in
private theorem seventeen_eighteen_minimum_root_density {n : Nat} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hn : n = 17 ∨ n = 18) :
    (if n = 17 then 34 else 45) ≤ G.edgeFinset.card := by
  by_contra! hSmall
  have hPositive : 0 < n := by omega
  obtain ⟨v, _, hv⟩ := exists_min_image (univ : Finset (Fin n)) (fun x => G.degree x)
    ⟨⟨0, hPositive⟩, mem_univ _⟩
  let N := G.neighborFinset v
  let S := Gᶜ.neighborFinset v
  let d := G.degree v
  have hMin (x : Fin n) : d ≤ G.degree x := hv x (mem_univ _)
  have hTotal := sum_le_sum (s := (univ : Finset (Fin n))) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hTotal
  have hD : d ≤ n - 14 := by
    rcases hn with rfl | rfl <;> norm_num at hSmall hTotal ⊢ <;> omega
  have hS : S.card = n - 1 - d := by
    change (Gᶜ.neighborFinset v).card = n - 1 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hN : N.card = d := G.card_neighborFinset_eq_degree v
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v (k := S.card) rfl
    (coarse_four_four_floor (by omega) (by omega))
  change coarseFourFourFloor S.card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card at hFloor
  have hPart := residual_root_edge_partition G v
  change G.edgeFinset.card = d + (G.induce (N : Set (Fin n))).edgeFinset.card +
    (G.induce (S : Set (Fin n))).edgeFinset.card + ∑ x ∈ N, (S.filter (G.Adj x)).card at hPart
  have hInside := nine_anchor_root_neighbor_degree_sum (G := G) v
  change (∑ x ∈ N, G.degree x) = N.card + 2 * (G.induce (N : Set (Fin n))).edgeFinset.card +
    ∑ x ∈ N, (S.filter (G.Adj x)).card at hInside
  have hMinSum := sum_le_sum (s := N) (fun x _ => hMin x)
  rw [sum_const, smul_eq_mul, hN, hInside, hN] at hMinSum
  have hTri : (G.induce (N : Set (Fin n))).CliqueFree 3 := by
    apply (cliqueFree_induce_iff G (N : Set (Fin n)) 3).mpr
    intro T hT hClique
    exact hG _ (hClique.insert (a := v) fun x hx => (G.mem_neighborFinset _ _).mp (hT hx))
  have hCard : Fintype.card (N : Set (Fin n)) = d := by
    calc
      Fintype.card (N : Set (Fin n)) = Fintype.card N := Fintype.card_congr (Equiv.refl _)
      _ = N.card := Fintype.card_coe N
      _ = d := hN
  have hTuran := CliqueFree.card_edgeFinset_le (r := 2) hTri
  dsimp only at hTuran
  rw [hCard] at hTuran
  rw [hS] at hFloor
  rcases hn with rfl | rfl <;> norm_num at hSmall hD <;> interval_cases d <;>
    norm_num [coarseFourFourFloor] at hFloor hMinSum hTuran <;> omega

theorem residual_seventeen_edges_ge_34 {G : SimpleGraph (Fin 17)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 34 ≤ G.edgeFinset.card :=
  seventeen_eighteen_minimum_root_density hG hGc (Or.inl rfl)

theorem residual_eighteen_edges_ge_45 {G : SimpleGraph (Fin 18)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) : 45 ≤ G.edgeFinset.card :=
  seventeen_eighteen_minimum_root_density hG hGc (Or.inr rfl)

end Erdos151.Order67
