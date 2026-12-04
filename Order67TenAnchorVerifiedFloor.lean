import Order67TenAnchorFloor
import Order67ResidualRootDensity
import Order67TenResidueRooted

/-! The ten-anchor floor with both density and the tight residue checked in Lean. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor Std.Tactic.BVDecide.LRAT

theorem ten_anchor_mid_density_verified : TenAnchorMidDensity := by
  intro n hMin hMax G _ hG hGc
  interval_cases n
  · exact residual_twelve_edges_ge_26 hG hGc
  · exact residual_thirteen_edges_ge_33 hG hGc
  · exact residual_fourteen_edges_ge_39 hG hGc
  · exact residual_fifteen_edges_ge_47 hG hGc

open Classical in
/-- The verified density bounds and the tight-residue bare-endpoint bound
give an effective sum of at least 63. -/
theorem effective_floor_at_local_ten_of_bare_bound {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hBound : TenResidueBareBound) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_ten_of_residue_bounds hG hNo14 hI hLocal hSize
    (ten_anchor_actual_density_from_mid_sizes hG hNo14 hI hSize ten_anchor_mid_density_verified) hBound

open Classical in
/-- Every local independent ten-set has effective bare sum at least 63. -/
theorem effective_floor_at_local_ten {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_ten_of_bare_bound hG hNo14 hI hLocal hSize
    (fun _ _ hClique hInd hEdges => by
      by_contra! hMany
      exact twelve_residue_no_six_bare hClique hInd hEdges (by omega))

open Classical in
theorem effective_floor_at_local_ten_of_checked_traces {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (traces : Bool → Nat → Array IntAction)
    (hChecked : ∀ paths code, code ∈ tenResidueBaseCodes paths →
      check (traces paths code) (TenResidueFormula.fixedBaseFormula paths (residueBaseAdj code))) :
    63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_ten_of_bare_bound hG hNo14 hI hLocal hSize
    (ten_residue_bare_bound_of_checked_traces traces hChecked)

end Erdos151.Order67
