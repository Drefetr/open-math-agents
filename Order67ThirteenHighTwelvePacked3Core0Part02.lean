import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part2_rows_0 : List (Nat × Nat) := [(180461779421248,5), (180461779355648,3), (180461777256448,3), (213340723905569,4), (215539747161121,4), (213375083643937,66), (215574106899489,84), (213340723905568,5), (215642826376225,66), (215539747161120,5), (213376157385761,1), (215575180641313,1)]

private theorem packed_3_0_part2_check_0 :
    packed_3_0_part2_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_1 : List (Nat × Nat) := [(213375083643936,1), (215643900118049,1), (215574106899488,1), (213340723905536,1), (215646047601697,1), (215642826376224,1), (215539747161088,1), (213376190940193,33), (215575214195745,1), (213376157385760,1), (215643933672481,1), (215575180641312,1)]

private theorem packed_3_0_part2_check_1 :
    packed_3_0_part2_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_2 : List (Nat × Nat) := [(213375083643904,1), (215646081156129,1), (215643900118048,1), (215574106899456,1), (213340723904512,1), (215646148264993,49), (215646047601696,1), (215642826376192,1), (215539747160064,1), (213376191988769,2), (215575215244321,2), (213376190940192,2)]

private theorem packed_3_0_part2_check_2 :
    packed_3_0_part2_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_3 : List (Nat × Nat) := [(215646149313569,3), (215646151410721,3), (215646148264992,3), (213376192021537,65), (215575215277089,2), (213376191988768,2), (215643934753825,2), (215575215244320,2), (213376190940160,2), (215646149346337,3), (215646151443489,3), (215646149313568,3)]

private theorem packed_3_0_part2_check_3 :
    packed_3_0_part2_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_4 : List (Nat × Nat) := [(215646151509025,65), (215646151410720,3), (215646148264960,3), (213376192022561,4), (215575215278113,84), (213376192021536,5), (215643934754849,2), (215575215277088,2), (213376191988736,2), (215646082238497,2), (215643934753824,2), (215575215244288,2)]

private theorem packed_3_0_part2_check_4 :
    packed_3_0_part2_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_5 : List (Nat × Nat) := [(213376190939136,2), (215646149347361,3), (215646151444513,3), (215646149346336,3), (215646151510049,84), (215646151443488,3), (215646149313536,3), (215646151512097,4), (215646151509024,5), (215646151410688,3), (215646148263936,3), (215575215278145,4)]

private theorem packed_3_0_part2_check_5 :
    packed_3_0_part2_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_6 : List (Nat × Nat) := [(215643934754881,67), (215575215278112,5), (215646082238529,2), (215643934754848,2), (215575215277056,2), (215646149347393,50), (215646082238496,2), (215643934753792,2), (215575215243264,2), (215646151444545,3), (215646149347360,3), (215646151510081,66)]

private theorem packed_3_0_part2_check_6 :
    packed_3_0_part2_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_7 : List (Nat × Nat) := [(215646151444512,3), (215646149346304,3), (215646151512129,4), (215646151510048,5), (215646151443456,3), (215646149312512,3), (248525095994401,4), (250724119249953,4), (248559455732769,4), (250758478988321,84), (248525095994400,5), (250827198465057,4)]

private theorem packed_3_0_part2_check_7 :
    packed_3_0_part2_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_8 : List (Nat × Nat) := [(250724119249952,5), (248560529474593,4), (250759552730145,76), (248559455732768,5), (250828272206881,74), (250758478988320,101), (248525095994368,6), (250830419690529,4), (250827198465056,5), (250724119249920,6), (248560563029025,33), (250759586284577,1)]

private theorem packed_3_0_part2_check_8 :
    packed_3_0_part2_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_9 : List (Nat × Nat) := [(248560529474592,1), (250828305761313,1), (250759552730144,1), (248559455732736,1), (250830453244961,1), (250828272206880,1), (250758478988288,1), (248525095993344,1), (250830520353825,49), (250830419690528,1), (250827198465024,1), (250724119248896,1)]

private theorem packed_3_0_part2_check_9 :
    packed_3_0_part2_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_10 : List (Nat × Nat) := [(248560564077601,33), (250759587333153,33), (248560563029024,33), (250828306809889,1), (250759586284576,1), (248560529474560,1), (250830454293537,1), (250828305761312,1), (250759552730112,1), (248559455731712,1), (250830521402401,49), (250830453244960,1)]

private theorem packed_3_0_part2_check_10 :
    packed_3_0_part2_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part2_rows_11 : List (Nat × Nat) := [(250828272206848,1), (250758478987264,1), (248525095960576,1), (250830523499553,49), (250830520353824,49), (250830419690496,1), (250827198464000,1), (250724119216128,1), (248560564110369,4), (250759587365921,2), (248560564077600,2), (250828306842657,2)]

private theorem packed_3_0_part2_check_11 :
    packed_3_0_part2_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part2_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part2_rows_0,
  packed_3_0_part2_rows_1,
  packed_3_0_part2_rows_2,
  packed_3_0_part2_rows_3,
  packed_3_0_part2_rows_4,
  packed_3_0_part2_rows_5,
  packed_3_0_part2_rows_6,
  packed_3_0_part2_rows_7,
  packed_3_0_part2_rows_8,
  packed_3_0_part2_rows_9,
  packed_3_0_part2_rows_10,
  packed_3_0_part2_rows_11]

theorem packed_3_0_part2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part2_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part2_check_0
    · exact packed_3_0_part2_check_1
    · exact packed_3_0_part2_check_2
    · exact packed_3_0_part2_check_3
    · exact packed_3_0_part2_check_4
    · exact packed_3_0_part2_check_5
    · exact packed_3_0_part2_check_6
    · exact packed_3_0_part2_check_7
    · exact packed_3_0_part2_check_8
    · exact packed_3_0_part2_check_9
    · exact packed_3_0_part2_check_10
    · exact packed_3_0_part2_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part2_checked
end Erdos151.Order67.RankTwelveSupport
