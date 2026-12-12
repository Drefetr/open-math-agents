import Order67ThirteenHighTwelvePackedLookup
import Order67ThirteenHighTwelvePacked3Core1

/-! Coverage of the sorted incidence rows for omitted atlas entry 1 on 3 vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem packed_3_1_coverage : coreCovers 3 2176 (packedFound packed_3_1_blocks) = true := by
  decide +kernel

theorem packed_3_1_candidate_rejected {rows : List Nat} (h : CandidateRows 3 2176 rows) :
    ∃ p, packedCutCheck 3 2176 (packMasks rows) p = true := by
  obtain ⟨p,hp⟩ := packedFound_sound (coreCovers_sound packed_3_1_coverage h)
  exact ⟨p,packed_3_1_checked _ p hp⟩

#print axioms packed_3_1_coverage
#print axioms packed_3_1_candidate_rejected
end Erdos151.Order67.RankTwelveSupport
