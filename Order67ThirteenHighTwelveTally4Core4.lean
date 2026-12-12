import Order67ThirteenHighTwelveTally4Core4Part000

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_4_4_covered {rows : List Nat} (h : CandidateRows 4 206084 rows) :
    ∃ p, packedCutCheck 4 206084 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 4 ≤ 5) tally_4_4_menu_complete tally_4_4_node0 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_4_4_checked _ _ hp⟩
#print axioms tally_4_4_covered
end Erdos151.Order67.RankTwelveSupport
