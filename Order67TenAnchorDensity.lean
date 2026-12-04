import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Order67TenAnchorResidueBudget

/-! Only residue orders twelve through fifteen need additional density proofs. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

private theorem double_edge_complement_total {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    2 * G.edgeFinset.card + 2 * Gᶜ.edgeFinset.card = n * (n - 1) := by
  have hDegree (v : Fin n) : G.degree v + Gᶜ.degree v = n - 1 := by
    rw [G.degree_compl, Fintype.card_fin]
    have h := G.degree_lt_card_verts v
    rw [Fintype.card_fin] at h
    omega
  have hSum : (∑ v : Fin n, (G.degree v + Gᶜ.degree v)) = n * (n - 1) := by simp [hDegree]
  rwa [sum_add_distrib, G.sum_degrees_eq_twice_card_edges, Gᶜ.sum_degrees_eq_twice_card_edges] at hSum

/-- The density obligations that do not follow from Turán's theorem or
the already checked Ramsey and degree arguments at the other orders. -/
def TenAnchorMidDensity : Prop :=
  ∀ (n : Nat), 12 ≤ n → n ≤ 15 → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.CliqueFree 4 → Gᶜ.CliqueFree 4 → tenAnchorProfileFloor n ≤ G.edgeFinset.card

theorem ten_anchor_density_from_mid_sizes {n : Nat} (hn : n ≤ 17) (hMid : TenAnchorMidDensity)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) :
    tenAnchorProfileFloor n ≤ G.edgeFinset.card := by
  have hEdges := double_edge_complement_total G
  have hCo := CliqueFree.card_edgeFinset_le (r := 3) hGc
  have hDeg := sum_le_sum (s := (univ : Finset (Fin n)))
    (fun v _ => residual_degree_at_least_order_sub_nine hG hGc v)
  rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hDeg
  interval_cases n <;>
    first
    | exact hMid _ (by decide) (by decide) G hG hGc
    | exact residual_edges_ge_14_of_order_ten hG hGc
    | exact residual_edges_ge_19 hG hGc
    | norm_num [tenAnchorProfileFloor, tenAnchorCatalogueFloor, tenAnchorResidualEdgeFloor, Nat.choose] at * <;>
        first
        | omega
        | intro hBot
          have hEmpty := (edgeFinset_eq_empty (G := G)).mpr hBot
          have hZero : G.edgeFinset.card = 0 := by rw [hEmpty, card_empty]
          omega

open Classical in
theorem ten_anchor_actual_density_from_mid_sizes {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I)
    (hSize : I.card = 10) (hMid : TenAnchorMidDensity) :
    tenAnchorProfileFloor (residue (G := G) I).card ≤
      (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card := by
  classical
  let R := residue (G := G) I
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let B := (G.induce (R : Set (Fin 67))).comap e
  let f : Fin R.card ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hB : B = G.comap f := rfl
  have hCl : B.CliqueFree 4 := hG.comap (hB.symm ▸ (SimpleGraph.Embedding.comap f G).isContained)
  have hCo : Bᶜ.CliqueFree 4 := by
    intro S hS
    have hSInd : B.IsIndepSet S := by simpa only [isClique_compl] using hS.1
    have hInd : G.IsIndepSet (S.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
      obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
      exact hSInd hu hv (fun h => hne (congrArg f h)) hxy
    have hSub : S.map f ⊆ R := by
      intro x hx
      obtain ⟨u, _, rfl⟩ := mem_map.mp hx
      exact (e u).property
    have hSmall := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hInd
    rw [card_map, hS.2] at hSmall
    omega
  have h := ten_anchor_density_from_mid_sizes (ten_anchor_residue_order_bound hG hNo14 hI hSize) hMid B hCl hCo
  have hIso : B ≃g G.induce (R : Set (Fin 67)) := Iso.comap e _
  exact h.trans_eq hIso.card_edgeFinset_eq

end Erdos151.Order67
