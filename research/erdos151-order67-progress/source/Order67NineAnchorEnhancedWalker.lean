import Order67NineAnchorLargeDensity
import Order67NineAnchorHighResidueBound
import Order67ResidualFourteenTripleCertificate
import Order67TriangleFreeNineLink

/-! Walker's edge bounds using the nine-vertex link and stronger nonneighbor floors. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def ResidualFifteenDensity50 : Prop :=
  ∀ (B : SimpleGraph (Fin 15)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 50 ≤ B.edgeFinset.card

def ResidualSixteenDensity60 : Prop :=
  ∀ (B : SimpleGraph (Fin 16)) [DecidableRel B.Adj],
    B.CliqueFree 4 → Bᶜ.CliqueFree 4 → 60 ≤ B.edgeFinset.card

open Classical in
private theorem four_five_nine_link_edge_cap {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) {v : Fin n} (hDegree : G.degree v = 9) :
    (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card ≤ 17 := by
  let N := G.neighborFinset v
  have hCard : Fintype.card N = 9 := by
    rw [Fintype.card_coe]
    exact (G.card_neighborFinset_eq_degree v).trans hDegree
  let e : Fin 9 ≃ N := (Fintype.equivFinOfCardEq hCard).symm
  let H := G.induce (N : Set (Fin n))
  let B := H.comap e.toEmbedding
  let iso : B ≃g H := ⟨e, Iff.rfl⟩
  have hTri : H.CliqueFree 3 := by
    apply (cliqueFree_induce_iff G (N : Set (Fin n)) 3).mpr
    intro T hT hClique
    exact hG _ (hClique.insert (a := v) fun x hx => (G.mem_neighborFinset _ _).mp (hT hx))
  have hTriB : B.CliqueFree 3 := hTri.comap (SimpleGraph.Embedding.comap e.toEmbedding H).isContained
  have hCap (i : Fin 9) : B.degree i ≤ 4 := by
    rw [← iso.degree_eq i]
    change H.degree (e i) ≤ 4
    rw [induced_degree_eq_card_filter]
    exact four_five_neighbor_degree_cap hG hGc v (e i).property
  have h := triangle_free_nine_edges_le_seventeen hTriB hCap
  rwa [iso.card_edgeFinset_eq] at h

private def nearUpper (d : Nat) : Nat := if d = 9 then 17 else 2 * d

private def farLower : Nat → Nat
  | 10 => 14
  | 11 => 19
  | 12 => 26
  | 13 => 33
  | 14 => 41
  | 15 => 50
  | 16 => 60
  | 17 => 68
  | _ => 0

private theorem far_lower_checked {s : Nat} (hLow : 10 ≤ s) (hHigh : s ≤ 17)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60)
    (B : SimpleGraph (Fin s)) [DecidableRel B.Adj] (hB : B.CliqueFree 4) (hBc : Bᶜ.CliqueFree 4) :
    farLower s ≤ B.edgeFinset.card := by
  interval_cases s
  · exact residual_edges_ge_14_of_order_ten hB hBc
  · exact residual_edges_ge_19 hB hBc
  · exact residual_twelve_edges_ge_26 hB hBc
  · exact residual_thirteen_edges_ge_33 hB hBc
  · exact residual_fourteen_edges_ge_41 hB hBc
  · exact hFifteen B hB hBc
  · exact hSixteen B hB hBc
  · have hMin (v : Fin 17) (_ : v ∈ univ) := residual_degree_at_least_order_sub_nine hB hBc v
    have hSum := sum_le_sum hMin
    rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, B.sum_degrees_eq_twice_card_edges] at hSum
    norm_num [farLower] at hSum ⊢
    omega

private def enhancedSlope : Nat → Nat
  | 24 => 10
  | 25 => 11
  | 26 => 6
  | _ => 0

private def enhancedOffset : Nat → Nat
  | 24 => 422
  | 25 => 450
  | 26 => 540
  | _ => 0

open Classical in
private theorem enhanced_walker_score {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hLow : 24 ≤ n) (hHigh : n ≤ 26)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) (v : Fin n) :
    2 * (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card +
        2 * (Gᶜ.induce (Gᶜ.neighborFinset v : Set (Fin n))).edgeFinset.card +
        3 * (G.degree v * Gᶜ.degree v) ≤ enhancedSlope n * G.degree v + enhancedOffset n := by
  let S := Gᶜ.neighborFinset v
  have hOrder : S.card = n - 1 - G.degree v := by
    change (Gᶜ.neighborFinset v).card = n - 1 - G.degree v
    rw [Gᶜ.card_neighborFinset_eq_degree, G.degree_compl, Fintype.card_fin]
  have hUpper := four_five_degree_le_thirteen hG hGc v
  have hSmall : S.card ≤ 17 := clique_free_independence_three_card_le_seventeen hG
    (fun _ hs hi => four_five_root_nonneighbors_independence_le_three hGc v hs hi)
  have hLarge : 10 ≤ S.card := by omega
  have hFloor := four_five_root_nonneighbor_edge_floor_of hG hGc v (k := S.card) rfl
    (far_lower_checked hLarge hSmall hFifteen hSixteen)
  have hCap : (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card ≤ nearUpper (G.degree v) := by
    by_cases hd : G.degree v = 9
    · simpa [nearUpper, hd] using four_five_nine_link_edge_cap hG hGc hd
    · simpa [nearUpper, hd] using four_five_neighbor_edge_cap hG hGc v
  have hComp := complement_induced_edges_total G S
  change farLower S.card ≤ (G.induce (S : Set (Fin n))).edgeFinset.card at hFloor
  rw [← Gᶜ.card_neighborFinset_eq_degree]
  change 2 * (G.induce (G.neighborFinset v : Set (Fin n))).edgeFinset.card +
    2 * (Gᶜ.induce (S : Set (Fin n))).edgeFinset.card + 3 * (G.degree v * S.card) ≤ _
  interval_cases n <;> rw [hOrder] at hFloor hComp ⊢ <;>
    interval_cases hd : G.degree v <;>
    norm_num [farLower, nearUpper, enhancedSlope, enhancedOffset] at hFloor hComp hCap ⊢ <;> omega

private theorem enhanced_walker_density {n : Nat} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (hLow : 24 ≤ n) (hHigh : n ≤ 26)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) :
    n * (n - 1) * (n - 2) ≤ enhancedSlope n * (2 * G.edgeFinset.card) + n * enhancedOffset n := by
  have h := sum_le_sum (s := (univ : Finset (Fin n))) fun v _ =>
    enhanced_walker_score hG hGc hLow hHigh hFifteen hSixteen v
  rwa [walker_triangle_and_contact_identity, sum_add_distrib, ← mul_sum, sum_const,
    smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at h

theorem residual_twenty_four_edges_ge_101_of_enhanced_walker {G : SimpleGraph (Fin 24)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) : 101 ≤ G.edgeFinset.card := by
  have h := enhanced_walker_density hG hGc (by decide) (by decide) hFifteen hSixteen
  norm_num [enhancedSlope, enhancedOffset] at h
  omega

theorem residual_twenty_five_edges_ge_116_of_enhanced_walker {G : SimpleGraph (Fin 25)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) : 116 ≤ G.edgeFinset.card := by
  have h := enhanced_walker_density hG hGc (by decide) (by decide) hFifteen hSixteen
  norm_num [enhancedSlope, enhancedOffset] at h
  omega

theorem residual_twenty_six_edges_ge_130_of_enhanced_walker {G : SimpleGraph (Fin 26)}
    [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) : 130 ≤ G.edgeFinset.card := by
  have h := enhanced_walker_density hG hGc (by decide) (by decide) hFifteen hSixteen
  norm_num [enhancedSlope, enhancedOffset] at h
  omega

theorem nine_anchor_residue_order_le_twenty_four_of_enhanced_walker {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9)
    (hPack : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 51)
    (hFifteen : ResidualFifteenDensity50) (hSixteen : ResidualSixteenDensity60) :
    (residue (G := G) I).card ≤ 24 :=
  nine_anchor_residue_order_le_twenty_four_of_high_density hG hNo14 hI hLocal hSize hPack
    (fun _ _ hB hBc => residual_twenty_five_edges_ge_116_of_enhanced_walker hB hBc hFifteen hSixteen)
    (fun _ _ hB hBc => residual_twenty_six_edges_ge_130_of_enhanced_walker hB hBc hFifteen hSixteen)

end Erdos151.Order67
