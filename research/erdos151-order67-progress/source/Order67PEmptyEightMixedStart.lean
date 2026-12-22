import Order67PEmptyEightIsolatedComplete
import Order67PEmptyEightMixedTopology
import Order67PEmptyEightMixedIsolates

/-! The remaining mixed configuration at eight eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_forced_mixed_configuration
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    (∃ u ∈ U, ∃ v ∈ H \ U, Bare G u v) ∧
      (U.filter fun y => bareContacts G H y = 0).card ≤ 1 := by
  let U := H.filter fun y => spokes G H y = 8
  have hMixed : ∃ u ∈ H, spokes G H u = 8 ∧
      ∃ v ∈ H, spokes G H v ≠ 8 ∧ G.Adj u v := by
    by_contra h
    exact noP_eight_no_mixed_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (fun u hu hu8 v hv hv8 huv => h ⟨u,hu,hu8,v,hv,hv8,huv⟩)
  obtain ⟨a,ha,ha8,b,hb,hb8,hab⟩ := hMixed
  obtain ⟨u,hu,v,hv,huv⟩ := noP_eight_ordinary_mixed_forces_bare_mixed
    hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha8 hb hb8 hab
  have huU : u ∈ U := hu
  have hvX : v ∈ H \ U := hv
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hvX
  have hv8 : spokes G H v ≠ 8 := fun h => hvU (mem_filter.mpr ⟨hvH,h⟩)
  exact ⟨⟨u,huU,v,hvX,huv⟩,noP_eight_bare_mixed_at_most_one_isolate
    hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hvH hv8 huv⟩

#print axioms noP_eight_forced_mixed_configuration

end Erdos151.Order67.ThirteenHighThirteen
