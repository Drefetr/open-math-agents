import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part6_rows_0 : List (Nat × Nat) := [(216743446382625,2), (216674726904864,2), (216745593866273,2), (216743446381600,2), (216674726872064,2), (216745660975137,3), (216745663072289,3), (216745660974112,3), (216745663137825,65), (216745663071264,3), (216745660941312,3), (216674726905921,4)]

private theorem packed_3_0_part6_check_0 :
    packed_3_0_part6_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_1 : List (Nat × Nat) := [(216743446382657,67), (216674726905888,5), (216745593866305,2), (216743446382624,2), (216674726904832,2), (216745660975169,50), (216745593866272,2), (216743446381568,2), (216674726871040,2), (216745663072321,3), (216745660975136,3), (216745663137857,66)]

private theorem packed_3_0_part6_check_1 :
    packed_3_0_part6_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_2 : List (Nat × Nat) := [(216745663072288,3), (216745660974080,3), (216745663139905,4), (216745663137824,5), (216745663071232,3), (216745660940288,3), (251857990616097,4), (251859064357921,4), (251927783834657,10), (251857990616096,5), (251859097912353,4), (251927817389089,13)]

private theorem packed_3_0_part6_check_2 :
    packed_3_0_part6_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_3 : List (Nat × Nat) := [(251859064357920,5), (251929964872737,9), (251927783834656,10), (251857990616064,6), (251859098960929,33), (251927818437665,1), (251859097912352,1), (251929965921313,1), (251927817389088,1), (251859064357888,1), (251930033030177,49), (251929964872736,1)]

private theorem packed_3_0_part6_check_3 :
    packed_3_0_part6_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_4 : List (Nat × Nat) := [(251927783834624,1), (251857990615040,1), (251859098993697,33), (251927818470433,33), (251859098960928,33), (251929965954081,1), (251927818437664,1), (251859097912320,1), (251930033062945,49), (251929965921312,1), (251927817389056,1), (251859064356864,1)]

private theorem packed_3_0_part6_check_4 :
    packed_3_0_part6_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_5 : List (Nat × Nat) := [(251930035160097,49), (251930033030176,49), (251929964872704,1), (251927783833600,1), (251857990582272,1), (251859098994721,4), (251927818471457,2), (251859098993696,2), (251929965955105,2), (251927818470432,2), (251859098960896,2), (251930033063969,3)]

private theorem packed_3_0_part6_check_5 :
    packed_3_0_part6_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_6 : List (Nat × Nat) := [(251930035161121,3), (251930033062944,3), (251930035226657,6), (251930035160096,3), (251930033030144,3), (251859098994753,4), (251927818471489,13), (251859098994720,5), (251929965955137,2), (251927818471456,2), (251859098993664,2), (251930033064001,50)]

private theorem packed_3_0_part6_check_6 :
    packed_3_0_part6_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_7 : List (Nat × Nat) := [(251929965955104,2), (251927818470400,2), (251859098959872,2), (251930035161153,3), (251930033063968,3), (251930035226689,13), (251930035161120,3), (251930033062912,3), (251930035228737,5), (251930035226656,6), (251930035160064,3), (251930033029120,3)]

private theorem packed_3_0_part6_check_7 :
    packed_3_0_part6_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_8 : List (Nat × Nat) := [(251859098994754,4), (251927818471490,4), (251859098994752,5), (251929965955138,4), (251927818471488,5), (251859098994688,6), (251930033064002,50), (251929965955136,2), (251927818471424,2), (251859098992640,2), (251930035161154,50), (251930033064000,50)]

private theorem packed_3_0_part6_check_8 :
    packed_3_0_part6_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_9 : List (Nat × Nat) := [(251929965955072,2), (251927818469376,2), (251859098927104,2), (251930035226690,4), (251930035161152,3), (251930033063936,3), (251930035228738,4), (251930035226688,5), (251930035161088,3), (251930033061888,3), (251930035228802,4), (251930035228736,5)]

private theorem packed_3_0_part6_check_9 :
    packed_3_0_part6_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_10 : List (Nat × Nat) := [(251930035226624,6), (251930035159040,3), (251930032996352,3), (217738770416673,4), (217773130155041,66), (217841849631777,67), (217738770416672,5), (217774203896865,1), (217842923373601,18), (217773130155040,1), (217845070857249,1), (217841849631776,1)]

private theorem packed_3_0_part6_check_10 :
    packed_3_0_part6_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part6_rows_11 : List (Nat × Nat) := [(217738770416640,1), (217774237451297,33), (217842956928033,1), (217774203896864,1), (217845104411681,1), (217842923373600,1), (217773130155008,1), (217845171520545,49), (217845070857248,1), (217841849631744,1), (217738770415616,1), (217774238499873,2)]

private theorem packed_3_0_part6_check_11 :
    packed_3_0_part6_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part6_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part6_rows_0,
  packed_3_0_part6_rows_1,
  packed_3_0_part6_rows_2,
  packed_3_0_part6_rows_3,
  packed_3_0_part6_rows_4,
  packed_3_0_part6_rows_5,
  packed_3_0_part6_rows_6,
  packed_3_0_part6_rows_7,
  packed_3_0_part6_rows_8,
  packed_3_0_part6_rows_9,
  packed_3_0_part6_rows_10,
  packed_3_0_part6_rows_11]

theorem packed_3_0_part6_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part6_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part6_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part6_check_0
    · exact packed_3_0_part6_check_1
    · exact packed_3_0_part6_check_2
    · exact packed_3_0_part6_check_3
    · exact packed_3_0_part6_check_4
    · exact packed_3_0_part6_check_5
    · exact packed_3_0_part6_check_6
    · exact packed_3_0_part6_check_7
    · exact packed_3_0_part6_check_8
    · exact packed_3_0_part6_check_9
    · exact packed_3_0_part6_check_10
    · exact packed_3_0_part6_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part6_checked
end Erdos151.Order67.RankTwelveSupport
