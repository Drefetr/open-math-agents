import Order67ThirteenHighTwelveDiscard118All
import Order67ThirteenHighTwelveDiscardGraphOriginal

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph
open scoped Classical

theorem original_supplied_discard_118_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ¬Realizes G H (suppliedProfiles[118]?.getD default) := by
  rw [discard_profile_118_matches]
  exact original_discard_table_impossible hG hc hn ha profile_118_discard_static profile_118_discard_scan

#print axioms original_supplied_discard_118_impossible
end Erdos151.Order67.RankTwelveProfile
