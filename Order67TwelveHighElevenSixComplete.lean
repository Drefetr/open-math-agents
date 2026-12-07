import Order67TwelveHighElevenSixCompleteCore
import Order67TwelveHighElevenSupportScreen

/-! Close the twelve-high independence-eleven branch with at most six low spokes. -/
namespace Erdos151.Order67.TwelveHighEleven

open ElevenHighThirteen (spokes)

theorem Context.six_spokes_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : Context G H) (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) : False :=
  c.six_spokes_impossible_of_checks SupportScreen.checkedCrossingChunks
    SupportScreen.checkedCompletionChunks hSpokes

#print axioms Context.six_spokes_impossible

end Erdos151.Order67.TwelveHighEleven
