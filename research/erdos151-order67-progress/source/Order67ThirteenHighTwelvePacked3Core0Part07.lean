import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_3_0_part7_rows_0 : List (Nat × Nat) := [(217842957976609,2), (217774237451296,2), (217845172569121,3), (217845174666273,3), (217845171520544,3), (217774238532641,65), (217842958009377,2), (217774238499872,2), (217845105493025,2), (217842957976608,2), (217774237451264,2), (217845172601889,3)]

private theorem packed_3_0_part7_check_0 :
    packed_3_0_part7_rows_0.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_1 : List (Nat × Nat) := [(217845174699041,3), (217845172569120,3), (217845174764577,65), (217845174666272,3), (217845171520512,3), (217774238533665,4), (217842958010401,67), (217774238532640,5), (217845105494049,2), (217842958009376,2), (217774238499840,2), (217845172602913,50)]

private theorem packed_3_0_part7_check_1 :
    packed_3_0_part7_rows_1.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_2 : List (Nat × Nat) := [(217845105493024,2), (217842957976576,2), (217774237450240,2), (217845174700065,3), (217845172601888,3), (217845174765601,66), (217845174699040,3), (217845172569088,3), (217845174767649,4), (217845174764576,5), (217845174666240,3), (217845171519488,3)]

private theorem packed_3_0_part7_check_2 :
    packed_3_0_part7_rows_2.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_3 : List (Nat × Nat) := [(252923142505505,4), (252957502243873,4), (253026221720609,4), (252923142505504,5), (252958575985697,4), (253027295462433,13), (252957502243872,5), (253029442946081,4), (253026221720608,5), (252923142505472,6), (252958609540129,33), (253027329016865,1)]

private theorem packed_3_0_part7_check_3 :
    packed_3_0_part7_rows_3.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_4 : List (Nat × Nat) := [(252958575985696,1), (253029476500513,1), (253027295462432,1), (252957502243840,1), (253029543609377,49), (253029442946080,1), (253026221720576,1), (252923142504448,1), (252958610588705,33), (253027330065441,33), (252958609540128,33), (253029477549089,1)]

private theorem packed_3_0_part7_check_4 :
    packed_3_0_part7_rows_4.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_5 : List (Nat × Nat) := [(253027329016864,1), (252958575985664,1), (253029544657953,49), (253029476500512,1), (253027295462400,1), (252957502242816,1), (253029546755105,49), (253029543609376,49), (253029442946048,1), (253026221719552,1), (252923142471680,1), (252958610621473,4)]

private theorem packed_3_0_part7_check_5 :
    packed_3_0_part7_rows_5.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_6 : List (Nat × Nat) := [(253027330098209,2), (252958610588704,2), (253029477581857,2), (253027330065440,2), (252958609540096,2), (253029544690721,3), (253029546787873,3), (253029544657952,3), (253029546853409,4), (253029546755104,3), (253029543609344,3), (252958610622497,4)]

private theorem packed_3_0_part7_check_6 :
    packed_3_0_part7_rows_6.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_7 : List (Nat × Nat) := [(253027330099233,13), (252958610621472,5), (253029477582881,2), (253027330098208,2), (252958610588672,2), (253029544691745,50), (253029477581856,2), (253027330065408,2), (252958609539072,2), (253029546788897,3), (253029544690720,3), (253029546854433,13)]

private theorem packed_3_0_part7_check_7 :
    packed_3_0_part7_rows_7.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_8 : List (Nat × Nat) := [(253029546787872,3), (253029544657920,3), (253029546856481,4), (253029546853408,5), (253029546755072,3), (253029543608320,3), (252958610622529,4), (253027330099265,4), (252958610622496,5), (253029477582913,4), (253027330099232,5), (252958610621440,6)]

private theorem packed_3_0_part7_check_8 :
    packed_3_0_part7_rows_8.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_9 : List (Nat × Nat) := [(253029544691777,50), (253029477582880,2), (253027330098176,2), (252958610587648,2), (253029546788929,50), (253029544691744,50), (253029477581824,2), (253027330064384,2), (252958609506304,2), (253029546854465,4), (253029546788896,3), (253029544690688,3)]

private theorem packed_3_0_part7_check_9 :
    packed_3_0_part7_rows_9.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_10 : List (Nat × Nat) := [(253029546856513,4), (253029546854432,5), (253029546787840,3), (253029544656896,3), (253029546856577,4), (253029546856480,5), (253029546853376,6), (253029546754048,3), (253029543575552,3), (254022654133281,4), (254057013871649,4), (254125733348385,4)]

private theorem packed_3_0_part7_check_10 :
    packed_3_0_part7_rows_10.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

private def packed_3_0_part7_rows_11 : List (Nat × Nat) := [(254022654133280,5), (254058087613473,4), (254126807090209,12), (254057013871648,5), (254128954573857,4), (254125733348384,5), (254022654133248,6), (254058121167905,66), (254126840644641,12), (254058087613472,5), (254128988128289,12), (254126807090208,12)]

private theorem packed_3_0_part7_check_11 :
    packed_3_0_part7_rows_11.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by decide +kernel

def packed_3_0_part7_blocks : List (List (Nat × Nat)) := [
  packed_3_0_part7_rows_0,
  packed_3_0_part7_rows_1,
  packed_3_0_part7_rows_2,
  packed_3_0_part7_rows_3,
  packed_3_0_part7_rows_4,
  packed_3_0_part7_rows_5,
  packed_3_0_part7_rows_6,
  packed_3_0_part7_rows_7,
  packed_3_0_part7_rows_8,
  packed_3_0_part7_rows_9,
  packed_3_0_part7_rows_10,
  packed_3_0_part7_rows_11]

theorem packed_3_0_part7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_3_0_part7_blocks.flatten) :
    packedCutCheck 3 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 3 0 z.1 z.2) = true := by
    simp only [packed_3_0_part7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_3_0_part7_check_0
    · exact packed_3_0_part7_check_1
    · exact packed_3_0_part7_check_2
    · exact packed_3_0_part7_check_3
    · exact packed_3_0_part7_check_4
    · exact packed_3_0_part7_check_5
    · exact packed_3_0_part7_check_6
    · exact packed_3_0_part7_check_7
    · exact packed_3_0_part7_check_8
    · exact packed_3_0_part7_check_9
    · exact packed_3_0_part7_check_10
    · exact packed_3_0_part7_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_3_0_part7_checked
end Erdos151.Order67.RankTwelveSupport
