import order67_lean.lowerprices.Family
import order67_lean.lowerprices.Terminal
import order67_lean.lowerprices.Negative
import order67_lean.lowerprices.Wide26
import order67_lean.lowerprices.Selection
import order67_lean.lowerprices.Eight

namespace Erdos151.Order67.LowerPrices
open Reduction Exterior41 Lower33
variable {G : Host} {k : V → Nat}

example (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (L : Links G k) (h : Inputs L) : scale * (full G - 103) ≤ -983938586 :=
  excess26_scaled h4 cap H L h

example (h4 : K4Free G) (cap : Cap G) (H : highCount G = 26)
    (bad : ¬ Colourable (marked G)) (L : Links G k) (h : Inputs L)
    (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (fl : Weighted66 G) (pair : Pair66 G k) (small : exc (J G) ≤ 14) : False :=
  exclude26_e8 h4 cap H bad L h floor den fl pair small

example (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (H : highCount G = 26) (floor : WitnessCore.OrderFloor G 21) (den : WeakDensity G)
    (rows : ∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
      (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) →
        Contacts L ∧ Live26 G k) : False :=
  exclude_original26 h4 cap bad H floor den rows

example (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (h : highCount G = 32) (floor : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (density : (supportSize G : Int) < 2 * exc (J G))
    (span : exc (J G) ≤ 20 → ∀ Q, Witness G Q → order Q = supportSize G)
    (data : Selection.Data G) (graph : Selection.GraphRows G data)
    (prices : Selection.Prices G data) : False :=
  Selection.exclude32 h4 cap bad h floor rank density span data graph prices

example : Loss.get (Loss.lookup 21 8) 8 8 = 12 ∧
    P26_e30.book.f.cut = 26 ∧ wide.f.cut = 43457142903 := by decide +kernel
example : P26_e8.book.gap = -68139983565 ∧ P26_e8.book.f.correction = 39010 ∧
    P26_e8.book.upper = -68139944555 := by decide +kernel

#print axioms weighted66
#print axioms terminal56
#print axioms Trim.pair66
#print axioms Trim.of_deficit
#print axioms live_of_paid
#print axioms early_entry
#print axioms excess27
#print axioms excess28
#print axioms excess29
#print axioms exclude27_e8
#print axioms pays
#print axioms exclude
#print axioms crossing_identity
#print axioms completedLinks
#print axioms Anchors.eleven_thirteen
#print axioms Anchors.twelve
#print axioms listed
#print axioms Pay.back
#print axioms Pay.funded
#print axioms Pay.allocation
#print axioms Pure.of_lifts
#print axioms unit_bound
#print axioms aux_bound
#print axioms root_balance
#print axioms price_bound
#print axioms full_bound
#print axioms slice_bound
#print axioms P26_excess.columns
#print axioms P26_e8.columns
#print axioms P26_e30.columns
#print axioms excess26_scaled
#print axioms original26
#print axioms cut_eight
#print axioms live_drop
#print axioms initial_density
#print axioms terminal14
#print axioms e8_cut
#print axioms one_row
#print axioms exclude26_e8
#print axioms residual26
#print axioms loss_bound
#print axioms wide_cut
#print axioms wide_upper
#print axioms exclude26
#print axioms exclude_original26
#print axioms Selection.cent
#print axioms Selection.hinc
#print axioms Selection.fromScore
#print axioms Selection.exclude32

end Erdos151.Order67.LowerPrices
