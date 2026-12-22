import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part4_rows_0 : List (Nat × Nat) := [(9078625669217,3), (9079800074337,67), (9078625668128,3), (9079836774497,4), (9079800073248,4), (9079837921377,7), (9079836773408,4), (9079800038400,4), (9078624553026,5), (9078625634370,2), (9079800039490,36), (9078624553024,2)]

private theorem packed_4_2_part4_check_0 :
    packed_4_2_part4_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_1 : List (Nat × Nat) := [(9078625668162,50), (9079800073282,66), (9078625634368,2), (9079836773442,66), (9079800039488,66), (9078624552960,2), (9078625669218,3), (9079800074338,67), (9078625668160,3), (9079836774498,4), (9079800073280,4), (9079837921378,5)]

private theorem packed_4_2_part4_check_1 :
    packed_4_2_part4_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_2 : List (Nat × Nat) := [(9079836773440,4), (9079800039424,4), (9078625669251,6), (9079800074371,52), (9078625669216,3), (9079836774531,67), (9079800074336,67), (9078625668096,3), (9079837921411,6), (9079836774496,4), (9079800073216,4), (9079837957251,6)]

private theorem packed_4_2_part4_check_2 :
    packed_4_2_part4_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_3 : List (Nat × Nat) := [(9079837921376,7), (9079836773376,4), (9079800037376,4), (10174914954273,1), (10179211003937,4), (10174914955329,2), (10179211003969,4), (10174916070465,3), (10179211037761,4), (10179345255489,4), (10179211003936,4), (10174914955330,2)]

private theorem packed_4_2_part4_check_3 :
    packed_4_2_part4_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_4 : List (Nat × Nat) := [(10174916036674,2), (10179211003970,66), (10174914955328,2), (10174916070466,3), (10179211037762,4), (10179345255490,4), (10179211003968,4), (10174916071522,3), (10179211038818,67), (10174916070464,3), (10179345256546,4), (10179211037760,4)]

private theorem packed_4_2_part4_check_4 :
    packed_4_2_part4_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_5 : List (Nat × Nat) := [(10179349450850,5), (10179345255488,4), (10179211003904,4), (9076509574177,1), (9079733946401,4), (9076509575233,2), (9079733946433,4), (9076511737921,3), (9079734011969,4), (9079834708033,4), (9079733946400,4), (9076509575234,2)]

private theorem packed_4_2_part4_check_5 :
    packed_4_2_part4_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_6 : List (Nat × Nat) := [(9076511672386,2), (9079733946434,66), (9076509575232,2), (9076511737922,3), (9079734011970,4), (9079834708034,4), (9079733946432,4), (9076511739970,3), (9079734014018,67), (9076511737920,3), (9079834710082,4), (9079734011968,4)]

private theorem packed_4_2_part4_check_6 :
    packed_4_2_part4_rows_6.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_7 : List (Nat × Nat) := [(9079837856834,5), (9079834708032,4), (9079733946368,4), (9077583283233,1), (9079767499809,4), (9077583317025,2), (9079767500833,4), (9077585479713,3), (9079767566369,4), (9079835756577,81), (9079767499808,4), (9077583317057,2)]

private theorem packed_4_2_part4_check_7 :
    packed_4_2_part4_rows_7.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_8 : List (Nat × Nat) := [(9077585414209,2), (9079767500865,66), (9077583317024,2), (9077585479745,3), (9079767566401,4), (9079835756609,4), (9079767500832,4), (9077585481793,3), (9079767568449,67), (9077585479712,3), (9079835758657,4), (9079767566368,4)]

private theorem packed_4_2_part4_check_8 :
    packed_4_2_part4_rows_8.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_9 : List (Nat × Nat) := [(9079837889601,5), (9079835756576,4), (9079767499776,4), (9078657025057,1), (9078657057825,1), (9078659154977,1), (9079801054241,65), (9078657025056,1), (9078657058849,2), (9079801055265,4), (9078659221537,3), (9079801120801,4)]

private theorem packed_4_2_part4_check_9 :
    packed_4_2_part4_rows_9.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_10 : List (Nat × Nat) := [(9079836805153,7), (9079801054240,4), (9078657058881,2), (9078659156033,2), (9079801055297,66), (9078657058848,2), (9078659221569,3), (9079801120833,4), (9079836805185,4), (9079801055264,4), (9078659223617,3), (9079801122881,67)]

private theorem packed_4_2_part4_check_10 :
    packed_4_2_part4_rows_10.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part4_rows_11 : List (Nat × Nat) := [(9078659221536,3), (9079836807233,4), (9079801120800,4), (9079837922369,6), (9079836805152,4), (9079801054208,4), (9078657058882,5), (9078659156034,2), (9079801055298,36), (9078657058880,2), (9078659221570,50), (9079801120834,66)]

private theorem packed_4_2_part4_check_11 :
    packed_4_2_part4_rows_11.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part4_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part4_rows_0,
  packed_4_2_part4_rows_1,
  packed_4_2_part4_rows_2,
  packed_4_2_part4_rows_3,
  packed_4_2_part4_rows_4,
  packed_4_2_part4_rows_5,
  packed_4_2_part4_rows_6,
  packed_4_2_part4_rows_7,
  packed_4_2_part4_rows_8,
  packed_4_2_part4_rows_9,
  packed_4_2_part4_rows_10,
  packed_4_2_part4_rows_11]

theorem packed_4_2_part4_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part4_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part4_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part4_check_0
    · exact packed_4_2_part4_check_1
    · exact packed_4_2_part4_check_2
    · exact packed_4_2_part4_check_3
    · exact packed_4_2_part4_check_4
    · exact packed_4_2_part4_check_5
    · exact packed_4_2_part4_check_6
    · exact packed_4_2_part4_check_7
    · exact packed_4_2_part4_check_8
    · exact packed_4_2_part4_check_9
    · exact packed_4_2_part4_check_10
    · exact packed_4_2_part4_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part4_checked
end Erdos151.Order67.RankTwelveSupport
