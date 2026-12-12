import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part3_rows_0 : List (Nat × Nat) := [(9077550777377,1), (9077551926305,3), (9079835724833,4), (9077550811201,2), (9077551926337,3), (9079835724865,4), (9077551927393,3), (9079766519905,3), (9077551926304,3), (9079835725921,4), (9079837888609,4), (9079835724832,4)]

private theorem packed_4_1_part3_check_0 :
    packed_4_1_part3_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_1 : List (Nat × Nat) := [(9078624519201,1), (9078624551969,1), (9078625633313,1), (9079800038433,1), (9078624519200,1), (9078625668129,3), (9079836773409,4), (9078624553025,2), (9078625668161,3), (9079836773441,4), (9078625669217,3), (9079800074337,3)]

private theorem packed_4_1_part3_check_1 :
    packed_4_1_part3_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_2 : List (Nat × Nat) := [(9078625668128,3), (9079836774497,4), (9079837921377,4), (9079836773408,4), (9078624553026,2), (9078625634370,2), (9079800039490,2), (9078624553024,2), (9078625668162,3), (9079836773442,4), (9078625669218,3), (9079800074338,3)]

private theorem packed_4_1_part3_check_2 :
    packed_4_1_part3_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_3 : List (Nat × Nat) := [(9078625668160,3), (9079836774498,4), (9079837921378,4), (9079836773440,4), (9078625669251,6), (9079800074371,3), (9078625669216,3), (9079836774531,67), (9079800074336,3), (9078625668096,3), (9079837921411,4), (9079836774496,4)]

private theorem packed_4_1_part3_check_3 :
    packed_4_1_part3_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_4 : List (Nat × Nat) := [(9079837957251,6), (9079837921376,4), (9079836773376,4), (10174914954273,1), (10174916070465,3), (10179345255489,4), (10174914955330,2), (10174916070466,3), (10179345255490,4), (10174916071522,3), (10179211038818,3), (10174916070464,3)]

private theorem packed_4_1_part3_check_4 :
    packed_4_1_part3_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_5 : List (Nat × Nat) := [(10179345256546,4), (10179349450850,4), (10179345255488,4), (11274426549281,1), (11274427698209,3), (11278856883233,4), (11274426583105,2), (11274427698241,3), (11278856883265,4), (11274427699297,3), (11278722666593,3), (11274427698208,3)]

private theorem packed_4_1_part3_check_5 :
    packed_4_1_part3_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_6 : List (Nat × Nat) := [(11278856884321,4), (11278861078625,4), (11278856883232,4), (12373938177057,1), (12373938209825,1), (12373939291169,1), (12378234258465,1), (12373938177056,1), (12373939325985,3), (12378368511009,4), (12373938210881,2), (12373939326017,3)]

private theorem packed_4_1_part3_check_6 :
    packed_4_1_part3_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_7 : List (Nat × Nat) := [(12378368511041,4), (12373939327073,3), (12378234294369,3), (12373939325984,3), (12378368512097,4), (12378372706401,4), (12378368511008,4), (12373938210882,2), (12373939292226,2), (12378234259522,2), (12373938210880,2), (12373939326018,3)]

private theorem packed_4_1_part3_check_7 :
    packed_4_1_part3_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_8 : List (Nat × Nat) := [(12378368511042,4), (12373939327074,3), (12378234294370,3), (12373939326016,3), (12378368512098,4), (12378372706402,4), (12378368511040,4), (12373939327107,12), (12378234294403,3), (12373939327072,3), (12378368512131,67), (12378234294368,3)]

private theorem packed_4_1_part3_check_8 :
    packed_4_1_part3_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_9 : List (Nat × Nat) := [(12373939325952,3), (12378372706435,4), (12378368512096,4), (12378372837507,6), (12378372706400,4), (12378368510976,4), (9076509574177,1), (9076511737921,3), (9079834708033,4), (9076509575234,2), (9076511737922,3), (9079834708034,4)]

private theorem packed_4_1_part3_check_9 :
    packed_4_1_part3_rows_9.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_10 : List (Nat × Nat) := [(9076511739970,3), (9079734014018,3), (9076511737920,3), (9079834710082,4), (9079837856834,4), (9079834708032,4), (9077583283233,1), (9077585479713,3), (9079835756577,4), (9077583317057,2), (9077585479745,3), (9079835756609,4)]

private theorem packed_4_1_part3_check_10 :
    packed_4_1_part3_rows_10.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part3_rows_11 : List (Nat × Nat) := [(9077585481793,3), (9079767568449,3), (9077585479712,3), (9079835758657,4), (9079837889601,4), (9079835756576,4), (9078657025057,1), (9078657057825,1), (9078659154977,1), (9079801054241,1), (9078657025056,1), (9078659221537,3)]

private theorem packed_4_1_part3_check_11 :
    packed_4_1_part3_rows_11.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part3_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part3_rows_0,
  packed_4_1_part3_rows_1,
  packed_4_1_part3_rows_2,
  packed_4_1_part3_rows_3,
  packed_4_1_part3_rows_4,
  packed_4_1_part3_rows_5,
  packed_4_1_part3_rows_6,
  packed_4_1_part3_rows_7,
  packed_4_1_part3_rows_8,
  packed_4_1_part3_rows_9,
  packed_4_1_part3_rows_10,
  packed_4_1_part3_rows_11]

theorem packed_4_1_part3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part3_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part3_check_0
    · exact packed_4_1_part3_check_1
    · exact packed_4_1_part3_check_2
    · exact packed_4_1_part3_check_3
    · exact packed_4_1_part3_check_4
    · exact packed_4_1_part3_check_5
    · exact packed_4_1_part3_check_6
    · exact packed_4_1_part3_check_7
    · exact packed_4_1_part3_check_8
    · exact packed_4_1_part3_check_9
    · exact packed_4_1_part3_check_10
    · exact packed_4_1_part3_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part3_checked
end Erdos151.Order67.RankTwelveSupport
