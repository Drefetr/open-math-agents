import Order67G11SixteenCeiling
import Order67G11SeventeenColour

/-! Under the original hypotheses through seventeen highs a counterexample
must contain a noncolourable marked graph. -/
namespace Erdos151.Order67.G11.Seventeen
open Finset SimpleGraph RootedColoring Generalisation12.Luna
open scoped Classical

theorem marked_noncolourable (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 17) :
    ¬ ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c :=
  no_colour G h4 cap hc Sixteen.closed12_sound rfl rfl

#print axioms marked_noncolourable
end Erdos151.Order67.G11.Seventeen
