import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part4_rows_0 : List (Nat × Nat) := [(180425168290848,5), (180425202893857,1), (180460636374049,1), (180425201845280,1), (180461743670305,1), (180460635325472,1), (180425168290816,1), (180425202926625,33), (180460636406817,1), (180425202893856,1), (180461743703073,1), (180460636374048,1)]

private theorem packed_3_0_part4_check_0 :
    packed_3_0_part4_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_1 : List (Nat × Nat) := [(180425201845248,1), (180461778306081,49), (180461743670304,1), (180460635325440,1), (180425168289792,1), (180425202927649,2), (180460636407841,2), (180425202926624,2), (180461778307105,3), (180461779388449,3), (180461778306080,3), (180425202927681,65)]

private theorem packed_3_0_part4_check_1 :
    packed_3_0_part4_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_2 : List (Nat × Nat) := [(180460636407873,2), (180425202927648,2), (180461743704129,2), (180460636407840,2), (180425202926592,2), (180461778307137,3), (180461779388481,3), (180461778307104,3), (180461779422273,65), (180461779388448,3), (180461778306048,3), (180425202927682,4)]

private theorem packed_3_0_part4_check_2 :
    packed_3_0_part4_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_3 : List (Nat × Nat) := [(180460636407874,67), (180425202927680,5), (180461743704130,2), (180460636407872,2), (180425202927616,2), (180461778307138,50), (180461743704128,2), (180460636407808,2), (180425202925568,2), (180461779388482,3), (180461778307136,3), (180461779422274,66)]

private theorem packed_3_0_part4_check_3 :
    packed_3_0_part4_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_4 : List (Nat × Nat) := [(180461779388480,3), (180461778307072,3), (180461779423330,4), (180461779422272,5), (180461779388416,3), (180461778305024,3), (215608466637857,4), (215609540379681,66), (215644973859873,67), (215608466637856,5), (215609573934113,1), (215645007414305,1)]

private theorem packed_3_0_part4_check_4 :
    packed_3_0_part4_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_5 : List (Nat × Nat) := [(215609540379680,1), (215646114710561,1), (215644973859872,1), (215608466637824,1), (215609574982689,33), (215645008462881,1), (215609573934112,1), (215646115759137,1), (215645007414304,1), (215609540379648,1), (215646150362145,49), (215646114710560,1)]

private theorem packed_3_0_part4_check_5 :
    packed_3_0_part4_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_6 : List (Nat × Nat) := [(215644973859840,1), (215608466636800,1), (215609575015457,2), (215645008495649,2), (215609574982688,2), (215646150394913,3), (215646151476257,3), (215646150362144,3), (215609575016481,65), (215645008496673,2), (215609575015456,2), (215646115792929,2)]

private theorem packed_3_0_part4_check_6 :
    packed_3_0_part4_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_7 : List (Nat × Nat) := [(215645008495648,2), (215609574982656,2), (215646150395937,3), (215646151477281,3), (215646150394912,3), (215646151511073,65), (215646151476256,3), (215646150362112,3), (215609575016513,4), (215645008496705,67), (215609575016480,5), (215646115792961,2)]

private theorem packed_3_0_part4_check_7 :
    packed_3_0_part4_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_8 : List (Nat × Nat) := [(215645008496672,2), (215609575015424,2), (215646150395969,50), (215646115792928,2), (215645008495616,2), (215609574981632,2), (215646151477313,3), (215646150395936,3), (215646151511105,66), (215646151477280,3), (215646150394880,3), (215646151512161,4)]

private theorem packed_3_0_part4_check_8 :
    packed_3_0_part4_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_9 : List (Nat × Nat) := [(215646151511072,5), (215646151476224,3), (215646150361088,3), (250792838726689,4), (250793912468513,12), (250829345948705,4), (250792838726688,5), (250793946022945,12), (250829379503137,13), (250793912468512,12), (250830486799393,4), (250829345948704,5)]

private theorem packed_3_0_part4_check_9 :
    packed_3_0_part4_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_10 : List (Nat × Nat) := [(250792838726656,6), (250793947071521,33), (250829380551713,1), (250793946022944,1), (250830487847969,1), (250829379503136,1), (250793912468480,1), (250830522450977,49), (250830486799392,1), (250829345948672,1), (250792838725632,1), (250793947104289,33)]

private theorem packed_3_0_part4_check_10 :
    packed_3_0_part4_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part4_rows_11 : List (Nat × Nat) := [(250829380584481,33), (250793947071520,33), (250830487880737,1), (250829380551712,1), (250793946022912,1), (250830522483745,49), (250830487847968,1), (250829379503104,1), (250793912467456,1), (250830523565089,49), (250830522450976,49), (250830486799360,1)]

private theorem packed_3_0_part4_check_11 :
    packed_3_0_part4_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part4_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part4_rows_0,
  packed_3_0_part4_rows_1,
  packed_3_0_part4_rows_2,
  packed_3_0_part4_rows_3,
  packed_3_0_part4_rows_4,
  packed_3_0_part4_rows_5,
  packed_3_0_part4_rows_6,
  packed_3_0_part4_rows_7,
  packed_3_0_part4_rows_8,
  packed_3_0_part4_rows_9,
  packed_3_0_part4_rows_10,
  packed_3_0_part4_rows_11]

theorem packed_3_0_part4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part4_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part4_check_0
    · exact packed_3_0_part4_check_1
    · exact packed_3_0_part4_check_2
    · exact packed_3_0_part4_check_3
    · exact packed_3_0_part4_check_4
    · exact packed_3_0_part4_check_5
    · exact packed_3_0_part4_check_6
    · exact packed_3_0_part4_check_7
    · exact packed_3_0_part4_check_8
    · exact packed_3_0_part4_check_9
    · exact packed_3_0_part4_check_10
    · exact packed_3_0_part4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part4_checked
end Erdos151.Order67.RankTwelveSupport
