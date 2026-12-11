import Order67ThirteenHighTwelveSevenSpokeTwoProfiles
import Order67ThirteenHighTwelveSevenSpokeP3Impossible
import Order67ThirteenHighTwelveSevenSpokeP3P2Frame

/-! The three-vertex path with an edge and two isolates is the remaining seven-hub shape. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_ten_p3_p2_only
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : (eightTenHighs G H).card = 7) : ∃ k, Nonempty (SevenTenP3P2Frame G H k) := by
  obtain ⟨k,size,cycle,e,hTotal,hPos,hCycle,hAdj,hSep,hShape⟩ :=
    rank_twelve_seven_ten_component_classification_two_shapes ctx hH hAlpha hP
  rcases hShape with h | h
  · obtain ⟨F⟩ := seven_ten_p3_frame_of_profile size cycle e hTotal hPos hCycle hAdj hSep h
    exact (seven_ten_p3_four_isolates_impossible ctx hH hAlpha hP F).elim
  · exact ⟨k,seven_ten_p3_p2_frame_of_profile size cycle e hTotal hAdj hSep h⟩

#print axioms rank_twelve_seven_ten_p3_p2_only
end Erdos151.Order67.RankTwelveCrossing
