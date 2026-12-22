import Order67Generalisation12Stages
import Order67G11Bounds
import Order67G11Top
import Order67G11TopData

/-! Two-stage graph reduction with only labelled lower-order hypotheses. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open scoped Classical
open Generalisation12.Luna (Ceiling WeightedRows exclude67 ceiling59)

/-- Split on the actual bare degrees. The second branch uses the weight-37
clipped estimate, valid without a degree restriction beyond the safe cap.
It needs no rank classification or additional input from the caller. -/
theorem safe_fourteen_of_degree_ten_case
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13)
    (bounded : (∀ T, Safe G T → T.card ≤ 13) → (∀ v, bareDegree G v ≤ 10) → False) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  by_contra miss
  have cap (T) (hT : Safe G T) : T.card ≤ 13 :=
    Nat.le_of_lt_succ (lt_of_not_ge fun h => miss ⟨T,h,hT⟩)
  by_cases hb : ∀ v, bareDegree G v ≤ 10
  · exact bounded cap hb
  · exact G11.top_exclusion G G11.table12 G11.top14 G11.verified_top14 G11.table12_sound
      h4 cap (hc.trans (by decide))

theorem safe_fourteen_thirteen_high_of_weighted_rows
    (ceiling : Ceiling 12 59) (rows : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_of_degree_ten_case h4 hc fun cap hb =>
    exclude67 ceiling rows G h4 cap hc hb

theorem safe_fourteen_thirteen_high_two_stage
    (ceiling : Ceiling 11 52) (rows11 : WeightedRows rawStage60 48 52)
    (rows12 : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_thirteen_high_of_weighted_rows (ceiling59 ceiling rows11) rows12 h4 hc

theorem transversal_thirteen_high_two_stage
    (ceiling : Ceiling 11 52) (rows11 : WeightedRows rawStage60 48 52)
    (rows12 : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_thirteen_high_two_stage ceiling rows11 rows12 h4 hc)

#check safe_fourteen_thirteen_high_two_stage
#check transversal_thirteen_high_two_stage
#print axioms safe_fourteen_thirteen_high_of_weighted_rows
#print axioms safe_fourteen_thirteen_high_two_stage
#print axioms transversal_thirteen_high_two_stage
end Erdos151.Order67
