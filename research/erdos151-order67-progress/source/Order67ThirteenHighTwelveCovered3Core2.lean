import Order67ThirteenHighTwelvePackedLookup
import Order67ThirteenHighTwelvePacked3Core2

/-! Coverage of the sorted incidence rows for omitted atlas entry 2 on 3 vertices. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem packed_3_2_coverage : coreCovers 3 3204 (packedFound packed_3_2_blocks) = true := by
  decide +kernel

theorem packed_3_2_candidate_rejected {rows : List Nat} (h : CandidateRows 3 3204 rows) :
    ∃ p, packedCutCheck 3 3204 (packMasks rows) p = true := by
  obtain ⟨p,hp⟩ := packedFound_sound (coreCovers_sound packed_3_2_coverage h)
  exact ⟨p,packed_3_2_checked _ p hp⟩

#print axioms packed_3_2_coverage
#print axioms packed_3_2_candidate_rejected
end Erdos151.Order67.RankTwelveSupport
