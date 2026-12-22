import Order67G11PureSmallWeight

/-! The complement graph on the zero-contact outsiders. Its link
at z consists of the other vertices missing z in the original graph. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable (G : SimpleGraph (Fin 67)) (x z : Fin 67)

def link := ((Z G x).erase z).filter fun u => ¬ G.Adj z u
def h := (link G x z).card
def a := (A G x z).card
def w : Int := (h G x z : Int) - a G x z
def W := ∑ u ∈ Z G x, w G x u

structure SmallInfo : Prop where
  h4 : G.CliqueFree 4
  pure : G.degree x = bareDegree G x
  cap : ∀ U, Safe G U → U.card ≤ 13
  d : G.degree x = 10
  deflt : (∑ y ∈ S G x, m G x y) ≤ 2*(Z G x).card-11
  positive : ∀ v ∈ Z G x, 1 ≤ a G x v
  bound : ∀ v ∈ Z G x, h G x v ≤ 6
  many : ∀ v ∈ Z G x, h G x v = 6 →
    4 ≤ ((link G x v).filter fun u => 2 ≤ a G x u).card
  prism : ∀ v ∈ Z G x, h G x v = 6 → 2 ≤ a G x v →
    ∀ u ∈ link G x v, 2 ≤ a G x u ∧ 3 ≤ ((link G x v).filter (G.Adj u)).card

end
end Erdos151.Order67.G11.PureAnchor.Ten
