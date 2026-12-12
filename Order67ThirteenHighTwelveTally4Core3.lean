import Order67ThirteenHighTwelveTally4Core3Part000

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_4_3_node9 : tallyRows 4 139298 tally_4_3_found tally_4_3_menu 9 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨9,1,0,⟨1,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_4_3_node0
    · exact tally_4_3_node1
    · exact tally_4_3_node2
    · exact tally_4_3_node3
    · exact tally_4_3_node4
    · exact tally_4_3_node5
    · exact tally_4_3_node6
    · exact tally_4_3_node7
    · exact tally_4_3_node8
theorem tally_4_3_covered {rows : List Nat} (h : CandidateRows 4 139298 rows) :
    ∃ p, packedCutCheck 4 139298 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 4 ≤ 5) tally_4_3_menu_complete tally_4_3_node9 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_4_3_checked _ _ hp⟩
#print axioms tally_4_3_covered
end Erdos151.Order67.RankTwelveSupport
