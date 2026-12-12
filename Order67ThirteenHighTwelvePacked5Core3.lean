import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_5_3_rows_0 : List (Nat × Nat) := [(567316451394,2), (567316451460,3), (567316586628,4), (567489703044,5), (567383558210,2), (567383560322,3), (567383695490,4), (567489768578,5), (670392520770,2), (670392520836,3), (670392656004,4), (670568915076,5)]

private theorem packed_5_3_check_0 :
    packed_5_3_rows_0.all (fun z => packedCutCheck 5 8915072 z.1 z.2) = true := by decide +kernel

private def packed_5_3_rows_1 : List (Nat × Nat) := [(739111995458,2), (739111997570,3), (739112132738,4), (739288391810,5), (567385589826,2), (567385657410,3), (567385792578,4), (567489770562,5), (670459627586,2), (670459629698,3), (670459764866,4), (670568980610,5)]

private theorem packed_5_3_check_1 :
    packed_5_3_rows_1.all (fun z => packedCutCheck 5 8915072 z.1 z.2) = true := by decide +kernel

private def packed_5_3_rows_2 : List (Nat × Nat) := [(739179038786,2), (739179106370,3), (739179241538,4), (739288457282,5), (673513082946,2), (673513083012,3), (673513218180,4), (673790042244,5), (742232557634,2), (742232559746,3), (742232694914,4), (742509518978,5)]

private theorem packed_5_3_check_2 :
    packed_5_3_rows_2.all (fun z => packedCutCheck 5 8915072 z.1 z.2) = true := by decide +kernel

private def packed_5_3_rows_3 : List (Nat × Nat) := [(744379975746,2), (744380043330,3), (744380178498,4), (744657002562,5)]

private theorem packed_5_3_check_3 :
    packed_5_3_rows_3.all (fun z => packedCutCheck 5 8915072 z.1 z.2) = true := by decide +kernel

def packed_5_3_blocks : List (List (Nat × Nat)) := [
  packed_5_3_rows_0,
  packed_5_3_rows_1,
  packed_5_3_rows_2,
  packed_5_3_rows_3]

theorem packed_5_3_checked (s picks : Nat) (hm : (s,picks) ∈ packed_5_3_blocks.flatten) :
    packedCutCheck 5 8915072 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 5 8915072 z.1 z.2) = true := by
    simp only [packed_5_3_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact packed_5_3_check_0
    · exact packed_5_3_check_1
    · exact packed_5_3_check_2
    · exact packed_5_3_check_3
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_5_3_checked
end Erdos151.Order67.RankTwelveSupport
