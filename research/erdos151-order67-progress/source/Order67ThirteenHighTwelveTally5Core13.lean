import Order67ThirteenHighTwelveTally5Core13Part000

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_13_node11 : tallyRows 5 7594776 tally_5_13_found tally_5_13_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨24,1,0,⟨0,0,0,1,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_13_node0
    · exact tally_5_13_node1
    · exact tally_5_13_node2
    · exact tally_5_13_node3
    · exact tally_5_13_node4
    · exact tally_5_13_node5
    · exact tally_5_13_node6
    · exact tally_5_13_node7
    · exact tally_5_13_node8
    · exact tally_5_13_node9
    · exact tally_5_13_node10
theorem tally_5_13_node22 : tallyRows 5 7594776 tally_5_13_found tally_5_13_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨24,1,0,⟨0,0,0,1,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_13_node11
    · exact tally_5_13_node12
    · exact tally_5_13_node13
    · exact tally_5_13_node14
    · exact tally_5_13_node15
    · exact tally_5_13_node16
    · exact tally_5_13_node17
    · exact tally_5_13_node18
    · exact tally_5_13_node19
    · exact tally_5_13_node20
    · exact tally_5_13_node21
theorem tally_5_13_covered {rows : List Nat} (h : CandidateRows 5 7594776 rows) :
    ∃ p, packedCutCheck 5 7594776 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_13_menu_complete tally_5_13_node22 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_13_checked _ _ hp⟩
#print axioms tally_5_13_covered
end Erdos151.Order67.RankTwelveSupport
