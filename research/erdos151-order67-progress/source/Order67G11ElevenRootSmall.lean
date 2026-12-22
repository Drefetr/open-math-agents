import Order67G11ElevenRootSmallFour
import Order67G11ElevenRootSmallFive
import Order67G11ElevenRootFiniteFive

/-! At a pure degree-eleven root with at most six high anchors, at most
five zero-contact outsiders imply a clipped contact total of at least 148. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

theorem small_clipped (h4 : G.CliqueFree 4) (cap : ∀ T, Safe G T → T.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 11)
    (six : highBareContacts G x ≤ 6) (few : (Z G x).card ≤ 5) :
    148 ≤ (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x := by
  by_contra! cheap
  have H : Scarce G x := ⟨h4,cap,spare,pure,d,six,few,cheap⟩
  exact H.size.elim H.exclude_four (H.exclude_five tested5)

#print axioms small_clipped
end Erdos151.Order67.G11.PureAnchor.Eleven
