import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part2_rows_0 : List (Nat × Nat) := [(15672474207264,3), (15676907589665,4), (15676907720737,4), (15676907586592,4), (15672404936769,2), (15672472045633,2), (15676767012929,2), (15672404936736,2), (15672474208321,3), (15676907587649,4), (15672474210369,3), (15676769177665,3)]

private theorem packed_4_0_part2_check_0 :
    packed_4_0_part2_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_1 : List (Nat × Nat) := [(15672474208288,3), (15676907589697,4), (15676907720769,4), (15676907587616,4), (16771915482145,1), (16771916530721,1), (16771983639585,1), (16776278606881,1), (16771915482144,1), (16771916564513,2), (16771985836065,3), (16776419215393,4)]

private theorem packed_4_0_part2_check_1 :
    packed_4_0_part2_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_2 : List (Nat × Nat) := [(16771916564545,2), (16771983673409,2), (16776278640705,2), (16771916564512,2), (16771985836097,3), (16776419215425,4), (16771985838145,3), (16776280805441,3), (16771985836064,3), (16776419217473,4), (16776419348545,4), (16776419215392,4)]

private theorem packed_4_0_part2_check_2 :
    packed_4_0_part2_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_3 : List (Nat × Nat) := [(9075403359265,1), (9075403360322,2), (9075404443747,3), (9079837823075,4), (9076477068321,1), (9076477069378,2), (9076478185570,3), (9079837855842,4), (9077550777377,1), (9077550811201,2), (9077551927393,3), (9079837888609,4)]

private theorem packed_4_0_part2_check_3 :
    packed_4_0_part2_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_4 : List (Nat × Nat) := [(9078624519201,1), (9078624551969,1), (9078625633313,1), (9079800038433,1), (9078624519200,1), (9078624553025,2), (9078625669217,3), (9079837921377,4), (9078624553026,2), (9078625634370,2), (9079800039490,2), (9078624553024,2)]

private theorem packed_4_0_part2_check_4 :
    packed_4_0_part2_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_5 : List (Nat × Nat) := [(9078625669218,3), (9079837921378,4), (9078625669251,3), (9079800074371,3), (9078625669216,3), (9079837921411,4), (9079837957251,4), (9079837921376,4), (10174914954273,1), (10174914955330,2), (10174916071522,3), (10179349450850,4)]

private theorem packed_4_0_part2_check_5 :
    packed_4_0_part2_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_6 : List (Nat × Nat) := [(11274426549281,1), (11274426583105,2), (11274427699297,3), (11278861078625,4), (12373938177057,1), (12373938209825,1), (12373939291169,1), (12378234258465,1), (12373938177056,1), (12373938210881,2), (12373939327073,3), (12378372706401,4)]

private theorem packed_4_0_part2_check_6 :
    packed_4_0_part2_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_7 : List (Nat × Nat) := [(12373938210882,2), (12373939292226,2), (12378234259522,2), (12373938210880,2), (12373939327074,3), (12378372706402,4), (12373939327107,3), (12378234294403,3), (12373939327072,3), (12378372706435,4), (12378372837507,4), (12378372706400,4)]

private theorem packed_4_0_part2_check_7 :
    packed_4_0_part2_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_8 : List (Nat × Nat) := [(13473415201825,1), (13473415235649,2), (13473450953793,3), (13477884333121,4), (14572926829601,1), (14572926862369,1), (14572961465377,1), (14577256432673,1), (14572926829600,1), (14572926863425,2), (14572962581569,3), (14577395960897,4)]

private theorem packed_4_0_part2_check_8 :
    packed_4_0_part2_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_9 : List (Nat × Nat) := [(14572926863426,2), (14572961466434,2), (14577256433730,2), (14572926863424,2), (14572962581570,3), (14577395960898,4), (14572962582626,3), (14577257549922,3), (14572962581568,3), (14577395961954,4), (14577396093026,4), (14577395960896,4)]

private theorem packed_4_0_part2_check_9 :
    packed_4_0_part2_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_10 : List (Nat × Nat) := [(15672437408801,1), (15672438457377,1), (15672473060385,1), (15676768027681,1), (15672437408800,1), (15672438491169,2), (15672474209313,3), (15676907588641,4), (15672438491201,2), (15672473094209,2), (15676768061505,2), (15672438491168,2)]

private theorem packed_4_0_part2_check_10 :
    packed_4_0_part2_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part2_rows_11 : List (Nat × Nat) := [(15672474209345,3), (15676907588673,4), (15672474210401,3), (15676769177697,3), (15672474209312,3), (15676907589729,4), (15676907720801,4), (15676907588640,4), (9076509574177,1), (9076509575234,2), (9076511739970,3), (9079837856834,4)]

private theorem packed_4_0_part2_check_11 :
    packed_4_0_part2_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part2_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part2_rows_0,
  packed_4_0_part2_rows_1,
  packed_4_0_part2_rows_2,
  packed_4_0_part2_rows_3,
  packed_4_0_part2_rows_4,
  packed_4_0_part2_rows_5,
  packed_4_0_part2_rows_6,
  packed_4_0_part2_rows_7,
  packed_4_0_part2_rows_8,
  packed_4_0_part2_rows_9,
  packed_4_0_part2_rows_10,
  packed_4_0_part2_rows_11]

theorem packed_4_0_part2_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part2_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part2_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part2_check_0
    · exact packed_4_0_part2_check_1
    · exact packed_4_0_part2_check_2
    · exact packed_4_0_part2_check_3
    · exact packed_4_0_part2_check_4
    · exact packed_4_0_part2_check_5
    · exact packed_4_0_part2_check_6
    · exact packed_4_0_part2_check_7
    · exact packed_4_0_part2_check_8
    · exact packed_4_0_part2_check_9
    · exact packed_4_0_part2_check_10
    · exact packed_4_0_part2_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part2_checked
end Erdos151.Order67.RankTwelveSupport
