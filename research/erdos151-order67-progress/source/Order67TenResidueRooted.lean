import Order67TenResidueRootedDegreeThree
import Order67TenResidueRootedDegreeFour

/-! Pure Lean rooted-cut exclusion for six bare endpoints in the tight
twelve-vertex residue. -/

namespace Erdos151.Order67

open Finset SimpleGraph TenResidueRooted

theorem twelve_residue_bare_endpoints_le_five {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 4) (hEdges : G.edgeFinset.card = 26) :
    (bareIncidentVertices G).card ≤ 5 := by
  by_cases hThree : ∃ v, G.degree v = 3
  · obtain ⟨v, hv⟩ := hThree
    exact physical_bare_endpoints_le_five hG hGc hEdges v hv (by decide)
      (fun x => residual_degree_at_least_order_sub_nine hG hGc x)
      residual_atlas_cover_8 coverAtlasThree checked_degree_three
  · have hMin (v : Fin 12) : 4 ≤ G.degree v := by
      have hLower : 3 ≤ G.degree v := residual_degree_at_least_order_sub_nine hG hGc v
      have hNe : G.degree v ≠ 3 := fun he => hThree ⟨v, he⟩
      omega
    have hFour : ∃ v, G.degree v = 4 := by
      by_contra! hNo
      have hFive (v : Fin 12) : 5 ≤ G.degree v := by have := hMin v; have := hNo v; omega
      have hSum := sum_le_sum (s := (univ : Finset (Fin 12))) (fun v _ => hFive v)
      simp only [sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hSum
      rw [G.sum_degrees_eq_twice_card_edges] at hSum
      omega
    obtain ⟨v, hv⟩ := hFour
    exact physical_bare_endpoints_le_five hG hGc hEdges v hv (by decide) hMin
      residual_atlas_cover_7 residual_atlas_cover_4 checked_degree_four

theorem twelve_residue_no_six_bare {G : SimpleGraph (Fin 12)} [DecidableRel G.Adj]
    (hClique : G.CliqueFree 4) (hIndep : ∀ T : Finset (Fin 12), G.IsIndepSet T → T.card ≤ 3)
    (hEdges : G.edgeFinset.card = 26) (hMany : 6 ≤ (bareIncidentVertices G).card) : False := by
  have hGc : Gᶜ.CliqueFree 4 := by
    intro T hT
    have hI : G.IsIndepSet (T : Set (Fin 12)) := by
      intro x hx y hy hxy
      exact ((G.compl_adj x y).mp (hT.1 hx hy hxy)).2
    have hTop := hIndep T hI
    have hFour := hT.2
    omega
  have h := twelve_residue_bare_endpoints_le_five hClique hGc hEdges
  omega

end Erdos151.Order67
