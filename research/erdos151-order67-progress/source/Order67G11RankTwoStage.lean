import Order67G11StageRows
import Order67G11Ceilings
import Order67ThirteenHighTwoRanksCutoff
import Order67ThirteenHighElevenBareDegreeTenRound4

/-! Alternative use of the original rank-ten and rank-eleven reduction.
This route uses the degree-ten bound in both ranks and does not need
the clipped estimate for original graphs of larger bare degree. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open Generalisation12.Luna (Ceiling WeightedRows exclude67 ceiling59)
open scoped Classical

theorem safe_fourteen_thirteen_high_two_stage_by_rank
    (ceiling : Ceiling 11 52) (rows11 : WeightedRows rawStage60 48 52)
    (rows12 : WeightedRows rawStage67 55 59)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  have bound := exclude67 (ceiling59 ceiling rows11) rows12
  apply safe_fourteen_of_thirteen_high_remaining_two_ranks _ _ h4 hc
  · intro F hf hh hn ha _ _ _ _
    exact bound F hf hn hh.le
      (fun v => (bare_degree_le_independence_number F v).trans ha.le)
  · intro F hf hh hn ha _ _ _
    exact bound F hf hn hh.le
      (thirteen_high_rank_eleven_bare_degree_le_ten_round4 hf hh hn ha)

theorem safe_fourteen_thirteen_high_via_ranks
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T :=
  safe_fourteen_thirteen_high_two_stage_by_rank G11.ceiling52 G11.raw_rows60 G11.raw_rows67 h4 hc

theorem transversal_thirteen_high_via_ranks
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_thirteen_high_via_ranks h4 hc)

#check safe_fourteen_thirteen_high_two_stage_by_rank
#check safe_fourteen_thirteen_high_via_ranks
#check transversal_thirteen_high_via_ranks
#print axioms safe_fourteen_thirteen_high_two_stage_by_rank
#print axioms safe_fourteen_thirteen_high_via_ranks
#print axioms transversal_thirteen_high_via_ranks
end Erdos151.Order67
