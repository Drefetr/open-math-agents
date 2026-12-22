import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part1_rows_0 : List (Nat × Nat) := [(145277370532896,1), (145276229682176,1), (145239722459136,1), (144106959471649,2), (145240830837793,2), (144106959438880,2), (145277406217249,3), (145277407298593,3), (145277406184480,3), (144106959472673,65), (145240830838817,2), (144106959471648,2)]

private theorem packed_3_0_part1_check_0 :
    packed_3_0_part1_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_1 : List (Nat × Nat) := [(145276264319009,2), (145240830837792,2), (144106959438848,2), (145277406218273,3), (145277407299617,3), (145277406217248,3), (145277407333409,65), (145277407298592,3), (145277406184448,3), (144106959472705,4), (145240830838849,84), (144106959472672,5)]

private theorem packed_3_0_part1_check_1 :
    packed_3_0_part1_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_2 : List (Nat × Nat) := [(145276264319041,2), (145240830838816,2), (144106959471616,2), (145277371615297,2), (145276264319008,2), (145240830837760,2), (144106959437824,2), (145277406218305,3), (145277407299649,3), (145277406218272,3), (145277407333441,84), (145277407299616,3)]

private theorem packed_3_0_part1_check_2 :
    packed_3_0_part1_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_3 : List (Nat × Nat) := [(145277406217216,3), (145277407334497,4), (145277407333408,5), (145277407298560,3), (145277406183424,3), (145240830838850,4), (145276264319042,65), (145240830838848,5), (145277371615298,2), (145276264319040,2), (145240830838784,2), (145277406218306,50)]

private theorem packed_3_0_part1_check_3 :
    packed_3_0_part1_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_4 : List (Nat × Nat) := [(145277371615296,2), (145276264318976,2), (145240830836736,2), (145277407299650,3), (145277406218304,3), (145277407333442,65), (145277407299648,3), (145277406218240,3), (145277407334498,4), (145277407333440,5), (145277407299584,3), (145277406216192,3)]

private theorem packed_3_0_part1_check_4 :
    packed_3_0_part1_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_5 : List (Nat × Nat) := [(178190711555105,4), (180389734810657,4), (178191785296929,66), (180390808552481,84), (178190711555104,5), (180459528029217,67), (180389734810656,5), (178191818851361,1), (180390842106913,1), (178191785296928,1), (180459561583649,1), (180390808552480,1)]

private theorem packed_3_0_part1_check_5 :
    packed_3_0_part1_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_6 : List (Nat × Nat) := [(178190711555072,1), (180461709067297,1), (180459528029216,1), (180389734810624,1), (178191819899937,33), (180390843155489,1), (178191818851360,1), (180459562632225,1), (180390842106912,1), (178191785296896,1), (180461710115873,1), (180459561583648,1)]

private theorem packed_3_0_part1_check_6 :
    packed_3_0_part1_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_7 : List (Nat × Nat) := [(180390808552448,1), (178190711554048,1), (180461777224737,49), (180461709067296,1), (180459528029184,1), (180389734809600,1), (178191819932705,2), (180390843188257,2), (178191819899936,2), (180461777257505,3), (180461779354657,3), (180461777224736,3)]

private theorem packed_3_0_part1_check_7 :
    packed_3_0_part1_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_8 : List (Nat × Nat) := [(178191819933729,65), (180390843189281,2), (178191819932704,2), (180459562666017,2), (180390843188256,2), (178191819899904,2), (180461777258529,3), (180461779355681,3), (180461777257504,3), (180461779421217,65), (180461779354656,3), (180461777224704,3)]

private theorem packed_3_0_part1_check_8 :
    packed_3_0_part1_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_9 : List (Nat × Nat) := [(178191819933761,4), (180390843189313,84), (178191819933728,5), (180459562666049,2), (180390843189280,2), (178191819932672,2), (180461710149697,2), (180459562666016,2), (180390843188224,2), (178191819898880,2), (180461777258561,3), (180461779355713,3)]

private theorem packed_3_0_part1_check_9 :
    packed_3_0_part1_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_10 : List (Nat × Nat) := [(180461777258528,3), (180461779421249,84), (180461779355680,3), (180461777257472,3), (180461779423297,4), (180461779421216,5), (180461779354624,3), (180461777223680,3), (180390843189314,4), (180459562666050,65), (180390843189312,5), (180461710149698,2)]

private theorem packed_3_0_part1_check_10 :
    packed_3_0_part1_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part1_rows_11 : List (Nat × Nat) := [(180459562666048,2), (180390843189248,2), (180461777258562,50), (180461710149696,2), (180459562665984,2), (180390843187200,2), (180461779355714,3), (180461777258560,3), (180461779421250,65), (180461779355712,3), (180461777258496,3), (180461779423298,4)]

private theorem packed_3_0_part1_check_11 :
    packed_3_0_part1_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part1_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part1_rows_0,
  packed_3_0_part1_rows_1,
  packed_3_0_part1_rows_2,
  packed_3_0_part1_rows_3,
  packed_3_0_part1_rows_4,
  packed_3_0_part1_rows_5,
  packed_3_0_part1_rows_6,
  packed_3_0_part1_rows_7,
  packed_3_0_part1_rows_8,
  packed_3_0_part1_rows_9,
  packed_3_0_part1_rows_10,
  packed_3_0_part1_rows_11]

theorem packed_3_0_part1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part1_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part1_check_0
    · exact packed_3_0_part1_check_1
    · exact packed_3_0_part1_check_2
    · exact packed_3_0_part1_check_3
    · exact packed_3_0_part1_check_4
    · exact packed_3_0_part1_check_5
    · exact packed_3_0_part1_check_6
    · exact packed_3_0_part1_check_7
    · exact packed_3_0_part1_check_8
    · exact packed_3_0_part1_check_9
    · exact packed_3_0_part1_check_10
    · exact packed_3_0_part1_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part1_checked
end Erdos151.Order67.RankTwelveSupport
