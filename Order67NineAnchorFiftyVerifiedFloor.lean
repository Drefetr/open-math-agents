import Order67NineAnchorFifty
import Order67FourFiveSparseMiddleDensity
import Order67FourFiveDensityTwentyTwo
import Order67FourFiveDensityTwentyThree
import Order67ResidualFourteenTripleCertificate
import Order67NineAnchorDensityTwentyFourCertified

/-! Assemble the local nine-anchor floor from the checked residue density bounds. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

theorem nine_anchor_fifty_sparse_mid_density : NineAnchorFiftySparseMidDensity := by
  intro n hLow hHigh G _ hG hGc
  have hFourteen (B : SimpleGraph (Fin 14)) [DecidableRel B.Adj] := @residual_fourteen_edges_ge_41 B _
  have hFifteen : ResidualFifteenDensity49 := fun _ _ => residual_fifteen_edges_ge_49
  interval_cases n
  · exact residual_nineteen_edges_ge_56 hG hGc
  · exact residual_twenty_edges_ge_63 hG hGc
  · exact residual_twenty_one_edges_ge_72_of_fourteen_density hG hGc hFourteen
  · exact residual_twenty_two_edges_ge_82_of_four_four_density hG hGc hFourteen hFifteen
  · exact residual_twenty_three_edges_ge_90 hG hGc
  · exact residual_twenty_four_edges_ge_98 hG hGc

theorem effective_floor_at_local_nine_ge_fifty {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) :
    50 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_nine_ge_fifty_of_sparse_mid_density hG hNo14 hI hLocal hSize
    nine_anchor_fifty_sparse_mid_density

end Erdos151.Order67
