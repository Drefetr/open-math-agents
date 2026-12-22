import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part9_rows_0 : List (Nat × Nat) := [(15807696406561,2), (15809843890209,2), (15814138857505,2), (15807696405536,2), (15809913096225,3), (15814346475553,4), (15809913161761,3), (15814208129057,3), (15809913095200,3), (15814346541089,4), (15814346672161,4), (15814346474528,4)]

private theorem packed_4_0_part9_check_0 :
    packed_4_0_part9_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_1 : List (Nat × Nat) := [(14742543434785,5), (14742544483361,12), (14744691967009,12), (14748986934305,12), (14742543434784,6), (14742544516129,1), (14744691999777,1), (14748986967073,1), (14742544483360,1), (14744759108641,1), (14749054075937,1), (14744691967008,1)]

private theorem packed_4_0_part9_check_1 :
    packed_4_0_part9_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_2 : List (Nat × Nat) := [(14749188293665,1), (14748986934304,1), (14742543434752,1), (14742544517153,2), (14744761206817,3), (14749194586145,4), (14742544517185,12), (14744692000833,2), (14748986968129,2), (14742544517152,2), (14744761206849,3), (14749194586177,4)]

private theorem packed_4_0_part9_check_2 :
    packed_4_0_part9_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_3 : List (Nat × Nat) := [(14744761272385,12), (14749056239681,3), (14744761206816,3), (14749194651713,4), (14749194782785,12), (14749194586144,4), (14742544517186,12), (14744692000834,12), (14748986968130,12), (14742544517184,12), (14744759109698,2), (14749054076994,2)]

private theorem packed_4_0_part9_check_3 :
    packed_4_0_part9_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_4 : List (Nat × Nat) := [(14744692000832,2), (14749188294722,2), (14748986968128,2), (14742544517120,2), (14744761206850,3), (14749194586178,4), (14744761272386,12), (14749056239682,3), (14744761206848,3), (14749194651714,4), (14749194782786,12), (14749194586176,4)]

private theorem packed_4_0_part9_check_4 :
    packed_4_0_part9_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_5 : List (Nat × Nat) := [(14744761274434,5), (14749056241730,12), (14744761272384,6), (14749190459458,3), (14749056239680,3), (14744761206784,3), (14749194653762,4), (14749194784834,12), (14749194651712,4), (14749194788930,5), (14749194782784,6), (14749194586112,4)]

private theorem packed_4_0_part9_check_5 :
    packed_4_0_part9_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_6 : List (Nat × Nat) := [(15842021508129,11), (15842055062561,12), (15844202546209,12), (15848497513505,12), (15842021508128,11), (15842056111137,1), (15844203594785,1), (15848498562081,1), (15842055062560,1), (15844270703649,1), (15848565670945,1), (15844202546208,1)]

private theorem packed_4_0_part9_check_6 :
    packed_4_0_part9_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_7 : List (Nat × Nat) := [(15848699888673,1), (15848497513504,1), (15842021508096,1), (15842056143905,2), (15844272833569,3), (15848706212897,4), (15842056144929,12), (15844203628577,2), (15848498595873,2), (15842056143904,2), (15844272834593,3), (15848706213921,4)]

private theorem packed_4_0_part9_check_7 :
    packed_4_0_part9_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_8 : List (Nat × Nat) := [(15844272900129,12), (15848567867425,3), (15844272833568,3), (15848706279457,4), (15848706410529,12), (15848706212896,4), (15842056144961,5), (15844203628609,12), (15848498595905,12), (15842056144928,6), (15844270737473,2), (15848565704769,2)]

private theorem packed_4_0_part9_check_8 :
    packed_4_0_part9_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_9 : List (Nat × Nat) := [(15844203628576,2), (15848699922497,2), (15848498595872,2), (15842056143872,2), (15844272834625,3), (15848706213953,4), (15844272900161,12), (15848567867457,3), (15844272834592,3), (15848706279489,4), (15848706410561,12), (15848706213920,4)]

private theorem packed_4_0_part9_check_9 :
    packed_4_0_part9_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_10 : List (Nat × Nat) := [(15844272902209,5), (15848567869505,5), (15844272900128,6), (15848702087233,3), (15848567867424,3), (15844272833536,3), (15848706281537,4), (15848706412609,5), (15848706279456,4), (15848706416705,5), (15848706410528,6), (15848706212864,4)]

private theorem packed_4_0_part9_check_10 :
    packed_4_0_part9_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part9_rows_11 : List (Nat × Nat) := [(15875307504673,12), (15876381246497,12), (15878528730145,12), (15882823697441,12), (15875307504672,12), (15876414800929,1), (15878562284577,1), (15882857251873,1), (15876381246496,1), (15878629393441,1), (15882924360737,1), (15878528730144,1)]

private theorem packed_4_0_part9_check_11 :
    packed_4_0_part9_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part9_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part9_rows_0,
  packed_4_0_part9_rows_1,
  packed_4_0_part9_rows_2,
  packed_4_0_part9_rows_3,
  packed_4_0_part9_rows_4,
  packed_4_0_part9_rows_5,
  packed_4_0_part9_rows_6,
  packed_4_0_part9_rows_7,
  packed_4_0_part9_rows_8,
  packed_4_0_part9_rows_9,
  packed_4_0_part9_rows_10,
  packed_4_0_part9_rows_11]

theorem packed_4_0_part9_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part9_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part9_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part9_check_0
    · exact packed_4_0_part9_check_1
    · exact packed_4_0_part9_check_2
    · exact packed_4_0_part9_check_3
    · exact packed_4_0_part9_check_4
    · exact packed_4_0_part9_check_5
    · exact packed_4_0_part9_check_6
    · exact packed_4_0_part9_check_7
    · exact packed_4_0_part9_check_8
    · exact packed_4_0_part9_check_9
    · exact packed_4_0_part9_check_10
    · exact packed_4_0_part9_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part9_checked
end Erdos151.Order67.RankTwelveSupport
