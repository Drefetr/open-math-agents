import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part7_rows_0 : List (Nat × Nat) := [(12377160484928,2), (12378371655746,66), (12378334890048,2), (12377158387712,2), (12377160552514,3), (12378334957634,3), (12377160550464,3), (12378371657794,4), (12378372804674,4), (12378371655744,4), (12377160552578,11), (12378334957698,3)]

private theorem packed_4_1_part7_check_0 :
    packed_4_1_part7_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_1 : List (Nat × Nat) := [(12377160552512,3), (12378371657858,67), (12378334957632,3), (12377160550400,3), (12378372804738,4), (12378371657792,4), (12378372840578,6), (12378372804672,4), (12378371655680,4), (12377160552580,5), (12378334957700,5), (12377160552576,6)]

private theorem packed_4_1_part7_check_1 :
    packed_4_1_part7_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_2 : List (Nat × Nat) := [(12378371657860,52), (12378334957696,3), (12377160552448,3), (12378372804740,67), (12378371657856,67), (12378334957568,3), (12377160548352,3), (12378372840580,5), (12378372804736,4), (12378371657728,4), (12378372841700,5), (12378372840576,6)]

private theorem packed_4_1_part7_check_2 :
    packed_4_1_part7_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_3 : List (Nat × Nat) := [(12378372804608,4), (12378371653632,4), (10209273644065,1), (10209275807809,3), (10213704992833,4), (10209273645122,2), (10209275807810,3), (10213704992834,4), (10209275809858,3), (10213570777154,3), (10209275807808,3), (10213704994882,4)]

private theorem packed_4_1_part7_check_3 :
    packed_4_1_part7_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_4 : List (Nat × Nat) := [(10213709189186,4), (10213704992832,4), (11308785239073,1), (11308787435553,3), (11313216620577,4), (11308785272897,2), (11308787435585,3), (11313216620609,4), (11308787437633,3), (11313082404929,3), (11308787435552,3), (11313216622657,4)]

private theorem packed_4_1_part7_check_4 :
    packed_4_1_part7_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_5 : List (Nat × Nat) := [(11313220816961,4), (11313216620576,4), (12408296866849,1), (12408296899617,1), (12408298996769,1), (12412593964065,1), (12408296866848,1), (12408299063329,3), (12412728248353,4), (12408296900673,2), (12408299063361,3), (12412728248385,4)]

private theorem packed_4_1_part7_check_5 :
    packed_4_1_part7_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_6 : List (Nat × Nat) := [(12408299065409,13), (12412594032705,3), (12408299063328,3), (12412728250433,4), (12412732444737,4), (12412728248352,4), (12408296900674,2), (12408298997826,2), (12412593965122,2), (12408296900672,2), (12408299063362,3), (12412728248386,4)]

private theorem packed_4_1_part7_check_6 :
    packed_4_1_part7_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_7 : List (Nat × Nat) := [(12408299065410,3), (12412594032706,3), (12408299063360,3), (12412728250434,4), (12412732444738,4), (12412728248384,4), (12408299065474,5), (12412594032770,3), (12408299065408,3), (12412728250498,67), (12412594032704,3), (12408299063296,3)]

private theorem packed_4_1_part7_check_7 :
    packed_4_1_part7_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_8 : List (Nat × Nat) := [(12412732444802,4), (12412728250432,4), (12412732575874,5), (12412732444736,4), (12412728248320,4), (11343143928865,1), (11343147172897,3), (11347576357921,4), (11343145011233,2), (11343147173921,3), (11347576358945,4), (11343147175969,3)]

private theorem packed_4_1_part7_check_8 :
    packed_4_1_part7_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_9 : List (Nat × Nat) := [(11347442143265,3), (11343147172896,3), (11347576360993,4), (11347580555297,4), (11347576357920,4), (12442655556641,1), (12442656605217,1), (12442658702369,1), (12446953669665,1), (12442655556640,1), (12442658800673,3), (12447087985697,4)]

private theorem packed_4_1_part7_check_9 :
    packed_4_1_part7_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_10 : List (Nat × Nat) := [(12442656639009,2), (12442658801697,3), (12447087986721,4), (12442658803745,3), (12446953771041,3), (12442658800672,3), (12447087988769,4), (12447092183073,4), (12447087985696,4), (12442656639041,2), (12442658736193,2), (12446953703489,2)]

private theorem packed_4_1_part7_check_10 :
    packed_4_1_part7_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part7_rows_11 : List (Nat × Nat) := [(12442656639008,2), (12442658801729,3), (12447087986753,4), (12442658803777,13), (12446953771073,3), (12442658801696,3), (12447087988801,4), (12447092183105,4), (12447087986720,4), (12442658803841,5), (12446953771137,3), (12442658803744,3)]

private theorem packed_4_1_part7_check_11 :
    packed_4_1_part7_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part7_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part7_rows_0,
  packed_4_1_part7_rows_1,
  packed_4_1_part7_rows_2,
  packed_4_1_part7_rows_3,
  packed_4_1_part7_rows_4,
  packed_4_1_part7_rows_5,
  packed_4_1_part7_rows_6,
  packed_4_1_part7_rows_7,
  packed_4_1_part7_rows_8,
  packed_4_1_part7_rows_9,
  packed_4_1_part7_rows_10,
  packed_4_1_part7_rows_11]

theorem packed_4_1_part7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part7_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part7_check_0
    · exact packed_4_1_part7_check_1
    · exact packed_4_1_part7_check_2
    · exact packed_4_1_part7_check_3
    · exact packed_4_1_part7_check_4
    · exact packed_4_1_part7_check_5
    · exact packed_4_1_part7_check_6
    · exact packed_4_1_part7_check_7
    · exact packed_4_1_part7_check_8
    · exact packed_4_1_part7_check_9
    · exact packed_4_1_part7_check_10
    · exact packed_4_1_part7_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part7_checked
end Erdos151.Order67.RankTwelveSupport
