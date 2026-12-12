import Order67ThirteenHighTwelveFiveCoreIncidence

/-! The edgeless five-core fails the initial incidence balance. -/
namespace Erdos151.Order67.RankTwelveSupport

theorem tally_5_0_covered {rows : List Nat} (h : CandidateRows 5 0 rows) :
    ∃ p, packedCutCheck 5 0 (packMasks rows) p = true :=
  (five_empty_core_impossible h).elim

#print axioms tally_5_0_covered
end Erdos151.Order67.RankTwelveSupport
