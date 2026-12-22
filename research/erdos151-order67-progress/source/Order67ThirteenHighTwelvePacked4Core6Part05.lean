import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_6_part5_rows_0 : List (Nat × Nat) := [(9079800073248,4), (9078625633280,4), (9079837921377,5), (9079836773408,6), (9079800038400,4), (9078624518144,4), (9078624553026,164), (9078625634370,66), (9079800039490,66), (9078624553024,66), (9078625668162,1074), (9079800073282,66)]

private theorem packed_4_6_part5_check_0 :
    packed_4_6_part5_rows_0.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_1 : List (Nat × Nat) := [(9078625634368,66), (9079836773442,82), (9079800039488,66), (9078624552960,66), (9078625669218,52), (9079800074338,67), (9078625668160,67), (9079836774498,5), (9079800073280,4), (9078625634304,4), (9079837921378,5), (9079836773440,6)]

private theorem packed_4_6_part5_check_1 :
    packed_4_6_part5_rows_1.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_2 : List (Nat × Nat) := [(9079800039424,4), (9078624550912,4), (9078625669251,100), (9079800074371,6), (9078625669216,52), (9079836774531,99), (9079800074336,67), (9078625668096,67), (9079837921411,6), (9079836774496,7), (9079800073216,4), (9078625632256,4)]

private theorem packed_4_6_part5_check_2 :
    packed_4_6_part5_rows_2.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_3 : List (Nat × Nat) := [(9079837957251,6), (9079837921376,7), (9079836773376,8), (9079800037376,4), (9076509574177,65), (9076509575201,65), (9076511672353,65), (9079733946401,81), (9076509574176,65), (9076509575233,66), (9076511672385,4), (9079733946433,5)]

private theorem packed_4_6_part5_check_3 :
    packed_4_6_part5_rows_3.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_4 : List (Nat × Nat) := [(9076509575200,4), (9076511737921,67), (9079734011969,5), (9076511672352,4), (9079834708033,5), (9079733946400,6), (9076509574144,4), (9076509575234,66), (9076511672386,66), (9079733946434,82), (9076509575232,66), (9076511737922,67)]

private theorem packed_4_6_part5_check_4 :
    packed_4_6_part5_rows_4.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_5 : List (Nat × Nat) := [(9079734011970,5), (9076511672384,4), (9079834708034,5), (9079733946432,6), (9076509575168,4), (9076511739970,67), (9079734014018,83), (9076511737920,67), (9079834710082,5), (9079734011968,6), (9076511672320,4), (9079837856834,5)]

private theorem packed_4_6_part5_check_5 :
    packed_4_6_part5_rows_5.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_6 : List (Nat × Nat) := [(9079834708032,6), (9079733946368,7), (9076509573120,4), (9077583283233,65), (9077583316001,65), (9077585413153,65), (9079767499809,81), (9077583283232,65), (9077583317025,66), (9077585414177,4), (9079767500833,5), (9077583316000,4)]

private theorem packed_4_6_part5_check_6 :
    packed_4_6_part5_rows_6.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_7 : List (Nat × Nat) := [(9077585479713,67), (9079767566369,5), (9077585413152,4), (9079835756577,5), (9079767499808,6), (9077583283200,4), (9077583317057,66), (9077585414209,66), (9079767500865,82), (9077583317024,66), (9077585479745,67), (9079767566401,5)]

private theorem packed_4_6_part5_check_7 :
    packed_4_6_part5_rows_7.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_8 : List (Nat × Nat) := [(9077585414176,4), (9079835756609,5), (9079767500832,6), (9077583315968,4), (9077585481793,67), (9079767568449,83), (9077585479712,67), (9079835758657,5), (9079767566368,6), (9077585413120,4), (9079837889601,5), (9079835756576,6)]

private theorem packed_4_6_part5_check_8 :
    packed_4_6_part5_rows_8.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_9 : List (Nat × Nat) := [(9079767499776,7), (9077583282176,4), (9078657025057,148), (9078657057825,65), (9078659154977,65), (9079801054241,65), (9078657025056,65), (9078657058849,1057), (9078659156001,65), (9079801055265,65), (9078657057824,65), (9078659221537,1073)]

private theorem packed_4_6_part5_check_9 :
    packed_4_6_part5_rows_9.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_10 : List (Nat × Nat) := [(9079801120801,65), (9078659154976,65), (9079836805153,81), (9079801054240,65), (9078657025024,65), (9078657058881,36), (9078659156033,66), (9079801055297,66), (9078657058848,66), (9078659221569,67), (9079801120833,4), (9078659156000,4)]

private theorem packed_4_6_part5_check_10 :
    packed_4_6_part5_rows_10.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

private def packed_4_6_part5_rows_11 : List (Nat × Nat) := [(9079836805185,5), (9079801055264,4), (9078657057792,4), (9078659223617,67), (9079801122881,67), (9078659221536,67), (9079836807233,5), (9079801120800,4), (9078659154944,4), (9079837922369,5), (9079836805152,6), (9079801054208,4)]

private theorem packed_4_6_part5_check_11 :
    packed_4_6_part5_rows_11.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by decide +kernel

def packed_4_6_part5_blocks : List (List (Nat × Nat)) := [
  packed_4_6_part5_rows_0,
  packed_4_6_part5_rows_1,
  packed_4_6_part5_rows_2,
  packed_4_6_part5_rows_3,
  packed_4_6_part5_rows_4,
  packed_4_6_part5_rows_5,
  packed_4_6_part5_rows_6,
  packed_4_6_part5_rows_7,
  packed_4_6_part5_rows_8,
  packed_4_6_part5_rows_9,
  packed_4_6_part5_rows_10,
  packed_4_6_part5_rows_11]

theorem packed_4_6_part5_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_6_part5_blocks.flatten) :
    packedCutCheck 4 237832 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 237832 z.1 z.2) = true := by
    simp only [packed_4_6_part5_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_6_part5_check_0
    · exact packed_4_6_part5_check_1
    · exact packed_4_6_part5_check_2
    · exact packed_4_6_part5_check_3
    · exact packed_4_6_part5_check_4
    · exact packed_4_6_part5_check_5
    · exact packed_4_6_part5_check_6
    · exact packed_4_6_part5_check_7
    · exact packed_4_6_part5_check_8
    · exact packed_4_6_part5_check_9
    · exact packed_4_6_part5_check_10
    · exact packed_4_6_part5_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_6_part5_checked
end Erdos151.Order67.RankTwelveSupport
