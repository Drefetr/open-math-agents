import Order67ElevenAnchorFloorReduction
import Order67ElevenAnchorFiveFiveChecked
import Order67ElevenAnchorSixEight
import Order67ElevenAnchorSixNine

/-! At least 74 effective bare contacts from any ordinary local eleven-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem effective_floor_at_local_eleven
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) :
    74 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 :=
  effective_floor_at_local_eleven_of_remaining_cases eleven_anchor_five_five_excluded
    eleven_anchor_six_eight_excluded eleven_anchor_six_nine_excluded hG hNo14 hI hLocal hSize

#print axioms effective_floor_at_local_eleven

end Erdos151.Order67
