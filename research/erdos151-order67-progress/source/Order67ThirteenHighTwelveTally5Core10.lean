import Order67ThirteenHighTwelveTally5Core10Part000
import Order67ThirteenHighTwelveTally5Core10Part001

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem tally_5_10_node14 : tallyRows 5 15254024 tally_5_10_found tally_5_10_menu 6 0 2 0 ⟨0,0,0,0,0⟩ [0,0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_10_node0
    · exact tally_5_10_node1
    · exact tally_5_10_node2
    · exact tally_5_10_node3
    · exact tally_5_10_node4
    · exact tally_5_10_node5
    · exact tally_5_10_node6
    · exact tally_5_10_node7
    · exact tally_5_10_node8
    · exact tally_5_10_node9
    · exact tally_5_10_node10
    · exact tally_5_10_node11
    · exact tally_5_10_node12
    · exact tally_5_10_node13
theorem tally_5_10_node28 : tallyRows 5 15254024 tally_5_10_found tally_5_10_menu 7 0 2 0 ⟨0,0,0,0,0⟩ [0] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_10_node14
    · exact tally_5_10_node15
    · exact tally_5_10_node16
    · exact tally_5_10_node17
    · exact tally_5_10_node18
    · exact tally_5_10_node19
    · exact tally_5_10_node20
    · exact tally_5_10_node21
    · exact tally_5_10_node22
    · exact tally_5_10_node23
    · exact tally_5_10_node24
    · exact tally_5_10_node25
    · exact tally_5_10_node26
    · exact tally_5_10_node27
theorem tally_5_10_node42 : tallyRows 5 15254024 tally_5_10_found tally_5_10_menu 7 1 2 1 ⟨1,0,0,0,0⟩ [1] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_10_node29
    · exact tally_5_10_node30
    · exact tally_5_10_node31
    · exact tally_5_10_node32
    · exact tally_5_10_node33
    · exact tally_5_10_node34
    · exact tally_5_10_node35
    · exact tally_5_10_node36
    · exact tally_5_10_node37
    · exact tally_5_10_node38
    · exact tally_5_10_node39
    · exact tally_5_10_node40
    · exact tally_5_10_node41
theorem tally_5_10_node55 : tallyRows 5 15254024 tally_5_10_found tally_5_10_menu 8 0 2 0 ⟨0,0,0,0,0⟩ [] = true := by
  apply tallyRows_by_children _ _ _ _ _ _ _ _ _ _ [⟨0,0,0,⟨0,0,0,0,0⟩⟩,⟨1,0,1,⟨1,0,0,0,0⟩⟩,⟨2,0,1,⟨0,1,0,0,0⟩⟩,⟨3,1,0,⟨1,1,0,0,0⟩⟩,⟨4,0,1,⟨0,0,1,0,0⟩⟩,⟨5,1,0,⟨1,0,1,0,0⟩⟩,⟨6,1,0,⟨0,1,1,0,0⟩⟩,⟨7,1,0,⟨1,1,1,0,0⟩⟩,⟨8,0,1,⟨0,0,0,1,0⟩⟩,⟨10,1,0,⟨0,1,0,1,0⟩⟩,⟨12,1,0,⟨0,0,1,1,0⟩⟩,⟨14,1,0,⟨0,1,1,1,0⟩⟩,⟨16,0,1,⟨0,0,0,0,1⟩⟩,⟨17,1,0,⟨1,0,0,0,1⟩⟩]
  · decide +kernel
  · intro o ho
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ho
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact tally_5_10_node28
    · exact tally_5_10_node42
    · exact tally_5_10_node43
    · exact tally_5_10_node44
    · exact tally_5_10_node45
    · exact tally_5_10_node46
    · exact tally_5_10_node47
    · exact tally_5_10_node48
    · exact tally_5_10_node49
    · exact tally_5_10_node50
    · exact tally_5_10_node51
    · exact tally_5_10_node52
    · exact tally_5_10_node53
    · exact tally_5_10_node54
theorem tally_5_10_covered {rows : List Nat} (h : CandidateRows 5 15254024 rows) :
    ∃ p, packedCutCheck 5 15254024 (packMasks rows) p = true := by
  have hFound := tallyCovers_sound (by decide : 5 ≤ 5) tally_5_10_menu_complete tally_5_10_node55 h
  obtain ⟨p,hp⟩ := bucketFound_sound hFound
  exact ⟨p,packed_5_10_checked _ _ hp⟩
#print axioms tally_5_10_covered
end Erdos151.Order67.RankTwelveSupport
