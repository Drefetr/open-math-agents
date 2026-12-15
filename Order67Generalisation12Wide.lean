import Order67Generalisation12Conditional

/-! Alternative reductions covering the extra orders of the elementary G11 tables.
Neither theorem assumes a published numerical input or the truth of a replay.
The smaller graph bounds themselves are explicit hypotheses. -/
namespace Erdos151.Order67
open Finset SimpleGraph G12
open scoped Classical
namespace Generalisation12.Luna

theorem ceiling59_of_wide (ceiling : Ceiling 11 53) (rows : WeightedRows wideStage60 48 53) :
    Ceiling 12 59 := by
  intro V _ _ L _ _ cls
  refine ceiling59_of_original60 ?_ L cls.1 cls.2.1 cls.2.2.1 cls.2.2.2
  intro G
  exact physical_exclusion wideStage60 G rfl (by decide) (by decide) (by decide)
    48 53 (-23760) 85892 (fun hd hb h10 hk hp hq => wide_row60 hd hb h10 hk hp hq)
    (by intro H hH; omega) ceiling rows

theorem wide_exclude67 (ceiling : Ceiling 12 61) (rows : WeightedRows wideStage67 55 61)
    (G : SimpleGraph (Fin 67)) (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G ≤ 13) (hb : ∀ v, bareDegree G v ≤ 10) : False :=
  physical_exclusion wideStage67 G rfl (by decide) (by decide) (by decide)
    55 61 (-78884) 325339 (fun hd hb' h10 hk hp hq => wide_row67 hd hb' h10 hk hp hq)
    (by intro H hH; omega) ceiling rows h4 cap hc hb

end Generalisation12.Luna
open Generalisation12.Luna (Ceiling ReducedRows weightedRows_of_reduced wide_exclude67)

theorem safe_fourteen_thirteen_high_wide
    (ceiling : Ceiling 12 61) (floors : ReducedRows wideStage67 55 61)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    ∃ T, 14 ≤ T.card ∧ Safe G T := by
  have rows := weightedRows_of_reduced floors
  apply safe_fourteen_of_thirteen_high_remaining_two_ranks _ _ h4 hc
  · intro F hf hh hn ha _ _ _ _
    exact wide_exclude67 ceiling rows F hf hn hh.le
      (fun v => (bare_degree_le_independence_number F v).trans ha.le)
  · intro F hf hh hn ha _ _ _
    exact wide_exclude67 ceiling rows F hf hn hh.le
      (thirteen_high_rank_eleven_bare_degree_le_ten_round4 hf hh hn ha)

theorem transversal_thirteen_high_wide
    (ceiling : Ceiling 12 61) (floors : ReducedRows wideStage67 55 61)
    {G : SimpleGraph (Fin 67)} (h4 : G.CliqueFree 4) (hc : highCount G ≤ 13) :
    G.cliqueTransversalNumber ≤ 53 :=
  (exists_safe_iff_transversal_le (k := 14) h4 (by decide)).mp
    (safe_fourteen_thirteen_high_wide ceiling floors h4 hc)

#check safe_fourteen_thirteen_high_wide
#check transversal_thirteen_high_wide
#print axioms Generalisation12.Luna.ceiling59_of_wide
#print axioms safe_fourteen_thirteen_high_wide
#print axioms transversal_thirteen_high_wide
end Erdos151.Order67
