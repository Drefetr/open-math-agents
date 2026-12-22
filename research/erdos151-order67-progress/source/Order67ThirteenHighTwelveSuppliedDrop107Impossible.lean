import Order67ThirteenHighTwelveSuppliedDropLabels
import Order67ThirteenHighTwelveSuppliedMarkDropOriginal
import Order67ThirteenHighTwelveProfileDrop107All

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph
open scoped Classical
theorem rank_twelve_original_supplied_107_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum=12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    Realizes G H (suppliedProfiles[107]?.getD default) → False := by
  intro H hp
  rw [matches_profile107] at hp
  exact original_matched_markdrop_impossible hG hc hn ha (drop_labels_107).1 (drop_labels_107).2 all_profile107_drop_rows hp
#print axioms rank_twelve_original_supplied_107_impossible
end Erdos151.Order67.RankTwelveProfile
