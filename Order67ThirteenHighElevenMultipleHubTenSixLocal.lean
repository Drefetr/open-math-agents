import Order67ThirteenHighElevenMultipleHubBudget
import Order67ThirteenHighElevenZeroUniqueThreeNoDSpoke
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical in
theorem rank_eleven_ten_six_with_eleven_neighbor_local
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11)
    (hsH : s ∈ H) (hs10 : bareDegree G s = 10) (hs6 : spokes G H s = 6)
    (hsp : Bare G s p) : OrdinaryLocal G (bareRow G s) := by
  have hZero := rank_eleven_no_eight_spokes c hH hAlpha
  by_contra hNonlocal
  obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step
    (TwelveHighUpper.bare_row_independent s) hNonlocal
  have hChain : EnlargementChain (bareRow G s) J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨_,_,_,hKeep,_,hCap,_,_,_⟩ :=
    rank_eleven_zero_eights_ten_six_successor_profile c hH hAlpha hZero hsH hs10 hs6 hJ hChain
  have hpJ := hKeep (mem_filter.mpr ⟨hpH,hsp⟩)
  have := hCap p (mem_inter.mpr ⟨hpJ,hpH⟩)
  omega
#print axioms rank_eleven_ten_six_with_eleven_neighbor_local
end Erdos151.Order67
