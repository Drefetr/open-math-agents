import Order67ElevenAnchorCataloguePhysical
import Order67ElevenAnchorSixSeven
import Order67ElevenAnchorRemainingProfiles

/-! The single catalogue row of score below 72 is the six-vertex, seven-edge residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
theorem effective_floor_at_local_eleven_ge_seventy_two
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    72 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  by_contra! h
  have cut : (∑ x ∈ univ \ I, min (bareContacts G I x) 2) ≤ 73 := by omega
  have row := eleven_anchor_actual_profile_mem_catalogue hG hNo14 hI hLocal hSize cut
  obtain ⟨hOrder,hEdges⟩ := eleven_anchor_below_72_shape row h
  exact eleven_anchor_six_seven_excluded hG hNo14 hI hLocal hSize cut hOrder hEdges

end Erdos151.Order67
