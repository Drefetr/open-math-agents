import order67_lean.livedeletion.LiveDeletion
import order67_lean.endpoint25.OriginalCheck
import order67_lean.endpoint25.RangeCheck
import order67_lean.highcompletion.Consumer
import order67_lean.lowerdensity.Consumer
import order67_lean.lowerprices.Consumer
import order67_lean.selection32.Consumer

namespace Erdos151.Order67.WaveCheck
open Reduction Exterior41 Lower33
variable {G : Host}

theorem weakDensity (k : K4Free G) (cap : Cap G)
    (tests : LowerDensity.LocalTests G) : LowerPrices.WeakDensity G := by
  intro Q w
  have := LowerDensity.weakPrice k cap w (tests Q w)
  omega

open LowerPrices in
theorem exclude26 (h4 : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (H : highCount G = 26) (floor : WitnessCore.OrderFloor G 21) (tests : LowerDensity.LocalTests G)
    (rows : ∀ k (L : Links G k), (∀ x, Retains G x (k x)) →
      (∀ x, ∃ I, count I = k x ∧ Saturated (L.F x) ((marked G).adj x) I) →
        Contacts L ∧ Live26 G k) : False := by
  exact exclude_original26 h4 cap bad H floor (weakDensity h4 cap tests) rows

open Selection32 in
theorem price32 (k : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) (h32 : highCount G = 32)
    (floor27 : WitnessCore.OrderFloor G 27) (rank : RankBound G)
    (tables : LowerDensity.Tables) (upper : exc (J G) ≤ 20)
    (five : 1 ≤ count (fives G)) (bound : deficit G - exc (J G) ≤ 7)
    (fees : Charges12) :
    ∃ row, Matches G row ∧ PriceInequality G row (rowSaving G row) := by
  have h := LowerDensity.original k cap bad (by omega) floor27 tables rank
  exact necessary k cap bad h32 floor27 rank h.1 upper (h.2.2.1 upper).1 five bound fees

open LowerPrices in
theorem exclude26_of_plan (k : K4Free G) (cap : Cap G) (bad : ¬ Colourable (marked G))
    (hh : highCount G = 26) (floor : WitnessCore.OrderFloor G 21)
    (tests : LowerDensity.LocalTests G) (nine : ComparisonFloors.Nine) (elem : ComparisonFloors.Elementary)
    (rows : ∀ r (L : Links G r), (∀ x, Retains G x (r x)) →
      (∀ x, ∃ I, count I = r x ∧ Saturated (L.F x) ((marked G).adj x) I) →
      Contacts L ∧ ∃ p : LiveDeletion.Plan G floors56,
        p.potential (fun _ => True) ≤ width3 G r ∧ p.loss 0 (fun _ => True) ≤ loss26 G) :
    False := by
  exact LiveDeletion.exclude26 k cap bad hh floor (weakDensity k cap tests) nine elem rows

#print axioms exclude26_of_plan
#print axioms weakDensity
#print axioms exclude26
#print axioms price32
end Erdos151.Order67.WaveCheck
