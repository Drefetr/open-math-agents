import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_1_rows_0 : List (Nat × Nat) := [(567212777703,4), (567489601767,5), (567313440996,4), (567489700068,5), (567380549858,4), (567489765602,5), (567414104289,4), (567489798369,5), (670291992804,4), (670568816868,5), (739011469538,4), (739288293602,5)]

private theorem packed_5_1_check_0 :
    packed_5_1_rows_0.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by decide +kernel

private def packed_5_1_rows_1 : List (Nat × Nat) := [(773371207905,4), (773648031969,5), (567316586628,4), (567489703044,5), (567383695490,4), (567489768578,5), (567417249921,4), (567489801345,5), (670392656004,4), (670568915076,5), (739112132738,4), (739288391810,5)]

private theorem packed_5_1_check_1 :
    packed_5_1_rows_1.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by decide +kernel

private def packed_5_1_rows_2 : List (Nat × Nat) := [(773471871105,4), (773648130177,5), (567385792578,4), (567489770562,5), (567419347009,4), (567489803329,5), (670459764866,4), (670568980610,5), (739179241538,4), (739288457282,5), (773538979905,4), (773648195649,5)]

private theorem packed_5_1_check_2 :
    packed_5_1_rows_2.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by decide +kernel

private def packed_5_1_rows_3 : List (Nat × Nat) := [(567420395553,4), (567489804321,5), (670493319297,4), (670569013377,5), (739212795969,4), (739288490049,5), (773572534305,4), (773648228385,5), (673513218180,4), (673790042244,5), (742232694914,4), (742509518978,5)]

private theorem packed_5_1_check_3 :
    packed_5_1_rows_3.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by decide +kernel

private def packed_5_1_rows_4 : List (Nat × Nat) := [(776592433281,4), (776869257345,5), (744380178498,4), (744657002562,5), (778739916865,4), (779016740929,5), (779813658657,4), (780090482721,5)]

private theorem packed_5_1_check_4 :
    packed_5_1_rows_4.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by decide +kernel

def packed_5_1_blocks : List (List (Nat × Nat)) := [
  packed_5_1_rows_0,
  packed_5_1_rows_1,
  packed_5_1_rows_2,
  packed_5_1_rows_3,
  packed_5_1_rows_4]

theorem packed_5_1_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_1_blocks.flatten) :
    packedCutCheck 5 8912896 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 8912896 z.1 z.2) = true := by
    simp only [packed_5_1_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    · exact packed_5_1_check_0
    · exact packed_5_1_check_1
    · exact packed_5_1_check_2
    · exact packed_5_1_check_3
    · exact packed_5_1_check_4
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_1_checked
end Erdos151.Order67.RankTwelveSupport
