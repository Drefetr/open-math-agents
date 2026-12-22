import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_8_rows_0 : List (Nat × Nat) := [(661697728577,3), (670287663169,3), (661701922881,4), (670560292929,5), (670291988545,4), (670560424001,5), (670291857537,3), (670291988609,4), (670560424065,5), (670291857538,3), (670291988610,4), (670560424066,5)]

private theorem packed_5_8_check_0 :
    packed_5_8_rows_0.all (fun z => packedCutCheck 5 13190404 z.1 z.2) = true := by decide +kernel

private def packed_5_8_rows_1 : List (Nat × Nat) := [(670291857539,3), (670291988611,4), (670560424067,5), (670291923073,3), (670291990657,4), (670560426113,5), (670325411970,3), (670325543042,4), (670561472642,5), (670426075201,3), (670426206273,4), (670564618305,5)]

private theorem packed_5_8_check_1 :
    packed_5_8_rows_1.all (fun z => packedCutCheck 5 13190404 z.1 z.2) = true := by decide +kernel

private def packed_5_8_rows_2 : List (Nat × Nat) := [(671365599362,3), (671365730434,4), (671634165890,5), (672439341185,3), (672439472257,4), (672707907713,5), (673513082913,1), (673513083009,3), (673513214081,4), (673781649537,5), (673513082946,2), (673513083010,3)]

private theorem packed_5_8_check_2 :
    packed_5_8_rows_2.all (fun z => packedCutCheck 5 13190404 z.1 z.2) = true := by decide +kernel

private def packed_5_8_rows_3 : List (Nat × Nat) := [(673513214082,4), (673781649538,5), (673513083012,3), (673513214084,67), (673781649540,83), (673513083008,3), (673513218180,4), (673781653636,84), (673513214080,4), (673790042244,5), (673781649536,5)]

private theorem packed_5_8_check_3 :
    packed_5_8_rows_3.all (fun z => packedCutCheck 5 13190404 z.1 z.2) = true := by decide +kernel

def packed_5_8_blocks : List (List (Nat × Nat)) := [
  packed_5_8_rows_0,
  packed_5_8_rows_1,
  packed_5_8_rows_2,
  packed_5_8_rows_3]

theorem packed_5_8_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_8_blocks.flatten) :
    packedCutCheck 5 13190404 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 13190404 z.1 z.2) = true := by
    simp only [packed_5_8_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact packed_5_8_check_0
    · exact packed_5_8_check_1
    · exact packed_5_8_check_2
    · exact packed_5_8_check_3
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_8_checked
end Erdos151.Order67.RankTwelveSupport
