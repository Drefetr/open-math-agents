import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_2_part7_rows_0 : List (Nat × Nat) := [(10179311702081,67), (10178137294880,3), (10179348402241,4), (10179311700000,4), (10179349549121,6), (10179348400160,4), (10179311633408,4), (10178135132226,5), (10178137229378,2), (10179311634498,36), (10178135132224,2), (10178137294914,50)]

private theorem packed_4_2_part7_check_0 :
    packed_4_2_part7_rows_0.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part7_rows_1 : List (Nat × Nat) := [(10179311700034,66), (10178137229376,2), (10179348400194,66), (10179311634496,66), (10178135132160,2), (10178137296962,3), (10179311702082,67), (10178137294912,3), (10179348402242,4), (10179311700032,4), (10179349549122,5), (10179348400192,4)]

private theorem packed_4_2_part7_check_1 :
    packed_4_2_part7_rows_1.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part7_rows_2 : List (Nat × Nat) := [(10179311634432,4), (10178137297026,5), (10179311702146,52), (10178137296960,3), (10179348402306,67), (10179311702080,67), (10178137294848,3), (10179349549186,5), (10179348402240,4), (10179311699968,4), (10179349585026,5), (10179349549120,6)]

private theorem packed_4_2_part7_check_2 :
    packed_4_2_part7_rows_2.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part7_rows_3 : List (Nat × Nat) := [(10179348400128,4), (10179311632384,4), (10209273644065,1), (10213570709537,4), (10209273645121,2), (10213570709569,4), (10209275807809,3), (10213570775105,4), (10213704992833,4), (10213570709536,4), (10209273645122,2), (10209275742274,2)]

private theorem packed_4_2_part7_check_3 :
    packed_4_2_part7_rows_3.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part7_rows_4 : List (Nat × Nat) := [(10213570709570,66), (10209273645120,2), (10209275807810,3), (10213570775106,4), (10213704992834,4), (10213570709568,4), (10209275809858,3), (10213570777154,67), (10209275807808,3), (10213704994882,4), (10213570775104,4), (10213709189186,5)]

private theorem packed_4_2_part7_check_4 :
    packed_4_2_part7_rows_4.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

private def packed_4_2_part7_rows_5 : List (Nat × Nat) := [(10213704992832,4), (10213570709504,4)]

private theorem packed_4_2_part7_check_5 :
    packed_4_2_part7_rows_5.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by decide +kernel

def packed_4_2_part7_blocks : List (List (Nat × Nat)) := [
  packed_4_2_part7_rows_0,
  packed_4_2_part7_rows_1,
  packed_4_2_part7_rows_2,
  packed_4_2_part7_rows_3,
  packed_4_2_part7_rows_4,
  packed_4_2_part7_rows_5]

theorem packed_4_2_part7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_2_part7_blocks.flatten) :
    packedCutCheck 4 205056 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 205056 z.1 z.2) = true := by
    simp only [packed_4_2_part7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_2_part7_check_0
    · exact packed_4_2_part7_check_1
    · exact packed_4_2_part7_check_2
    · exact packed_4_2_part7_check_3
    · exact packed_4_2_part7_check_4
    · exact packed_4_2_part7_check_5
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_2_part7_checked
end Erdos151.Order67.RankTwelveSupport
