import Order67ElevenAnchorProfileCatalogue

open Finset
namespace Erdos151.Order67

open Classical in
/-- Every physical eleven-anchor profile below the desired floor occurs in
the finite arithmetic catalogue. -/
theorem eleven_anchor_actual_profile_mem_catalogue
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hcut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73) :
    let R := TwelveAnchorFloor.residue (G := G) I
    let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
    [∑ x ∈ univ \ I, min (bareContacts G I x) 2,
      R.card, (G.induce (R : Set (Fin 67))).edgeFinset.card,
      c 0, c 1, c 2, c 3] ∈ elevenAnchorProfiles73 := by
  let R := TwelveAnchorFloor.residue (G := G) I
  let c := elevenAnchorGroupCount I (elevenAnchorPrivateSize G I)
  obtain ⟨hz,hgroups,hprivate,heffective,hjoint⟩ :=
    eleven_anchor_actual_refined_numeric_budgets hG hNo14 hI hLocal hSize
  have hedges := eleven_anchor_residual_edge_floor hG hNo14 hI hSize
  have hbase := eleven_anchor_actual_refined_baseline_budget hG hNo14 hI hLocal hSize
  exact eleven_anchor_profiles73_arithmetic _ _ _ _ _ _ _
    hz hgroups hprivate heffective hcut hedges hbase hjoint

end Erdos151.Order67
