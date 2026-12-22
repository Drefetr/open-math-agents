import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part8_rows_0 : List (Nat × Nat) := [(14675972490272,1), (14676041729057,1), (14680336696353,1), (14676039599136,1), (14680470914081,1), (14680334566432,1), (14675971441664,1), (14675972524065,2), (14676041795617,3), (14680475174945,4), (14675972524097,12), (14676039632961,2)]

private theorem packed_4_0_part8_check_0 :
    packed_4_0_part8_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_1 : List (Nat × Nat) := [(14680334600257,2), (14675972524064,2), (14676041795649,3), (14680475174977,4), (14676041797697,12), (14680336764993,3), (14676041795616,3), (14680475177025,4), (14680475308097,6), (14680475174944,4), (14675972524098,11), (14676039632962,12)]

private theorem packed_4_0_part8_check_1 :
    packed_4_0_part8_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_2 : List (Nat × Nat) := [(14680334600258,12), (14675972524096,11), (14676041730114,2), (14680336697410,2), (14676039632960,2), (14680470915138,2), (14680334600256,2), (14675972524032,2), (14676041795650,3), (14680475174978,4), (14676041797698,12), (14680336764994,3)]

private theorem packed_4_0_part8_check_2 :
    packed_4_0_part8_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_3 : List (Nat × Nat) := [(14676041795648,3), (14680475177026,4), (14680475308098,12), (14680475174976,4), (14676041797762,5), (14680336765058,12), (14676041797696,6), (14680470982786,3), (14680336764992,3), (14676041795584,3), (14680475177090,4), (14680475308162,12)]

private theorem packed_4_0_part8_check_3 :
    packed_4_0_part8_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_4 : List (Nat × Nat) := [(14680475177024,4), (14680475312258,5), (14680475308096,6), (14680475174912,4), (15775449515041,11), (15775483069473,12), (15775550178337,12), (15779845145633,12), (15775449515040,11), (15775484118049,1), (15775551226913,1), (15779846194209,1)]

private theorem packed_4_0_part8_check_4 :
    packed_4_0_part8_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_5 : List (Nat × Nat) := [(15775483069472,1), (15775553324065,1), (15779848291361,1), (15775550178336,1), (15779982509089,1), (15779845145632,1), (15775449515008,1), (15775484150817,2), (15775553422369,3), (15779986801697,4), (15775484151841,12), (15775551260705,2)]

private theorem packed_4_0_part8_check_5 :
    packed_4_0_part8_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_6 : List (Nat × Nat) := [(15779846228001,2), (15775484150816,2), (15775553423393,3), (15779986802721,4), (15775553425441,12), (15779848392737,3), (15775553422368,3), (15779986804769,4), (15779986935841,12), (15779986801696,4), (15775484151873,5), (15775551260737,12)]

private theorem packed_4_0_part8_check_6 :
    packed_4_0_part8_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_7 : List (Nat × Nat) := [(15779846228033,5), (15775484151840,6), (15775553357889,2), (15779848325185,2), (15775551260704,2), (15779982542913,2), (15779846228000,2), (15775484150784,2), (15775553423425,3), (15779986802753,4), (15775553425473,12), (15779848392769,3)]

private theorem packed_4_0_part8_check_7 :
    packed_4_0_part8_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_8 : List (Nat × Nat) := [(15775553423392,3), (15779986804801,4), (15779986935873,5), (15779986802720,4), (15775553425537,5), (15779848392833,12), (15775553425440,6), (15779982610561,3), (15779848392736,3), (15775553422336,3), (15779986804865,4), (15779986935937,12)]

private theorem packed_4_0_part8_check_8 :
    packed_4_0_part8_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_9 : List (Nat × Nat) := [(15779986804768,4), (15779986940033,5), (15779986935840,6), (15779986801664,4), (13608672068641,1), (13608673151009,2), (13610889840673,3), (13615323220001,4), (14708183696417,1), (14708184744993,1), (14710332228641,1), (14714627195937,1)]

private theorem packed_4_0_part8_check_9 :
    packed_4_0_part8_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_10 : List (Nat × Nat) := [(14708183696416,1), (14708184778785,2), (14710401468449,3), (14714834847777,4), (14708184778817,2), (14710332262465,2), (14714627229761,2), (14708184778784,2), (14710401468481,3), (14714834847809,4), (14710401534017,3), (14714696501313,3)]

private theorem packed_4_0_part8_check_10 :
    packed_4_0_part8_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part8_rows_11 : List (Nat × Nat) := [(14710401468448,3), (14714834913345,4), (14714835044417,4), (14714834847776,4), (15807661769761,1), (15807695324193,1), (15809842807841,1), (15814137775137,1), (15807661769760,1), (15807696405537,2), (15809913095201,3), (15814346474529,4)]

private theorem packed_4_0_part8_check_11 :
    packed_4_0_part8_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part8_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part8_rows_0,
  packed_4_0_part8_rows_1,
  packed_4_0_part8_rows_2,
  packed_4_0_part8_rows_3,
  packed_4_0_part8_rows_4,
  packed_4_0_part8_rows_5,
  packed_4_0_part8_rows_6,
  packed_4_0_part8_rows_7,
  packed_4_0_part8_rows_8,
  packed_4_0_part8_rows_9,
  packed_4_0_part8_rows_10,
  packed_4_0_part8_rows_11]

theorem packed_4_0_part8_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part8_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part8_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part8_check_0
    · exact packed_4_0_part8_check_1
    · exact packed_4_0_part8_check_2
    · exact packed_4_0_part8_check_3
    · exact packed_4_0_part8_check_4
    · exact packed_4_0_part8_check_5
    · exact packed_4_0_part8_check_6
    · exact packed_4_0_part8_check_7
    · exact packed_4_0_part8_check_8
    · exact packed_4_0_part8_check_9
    · exact packed_4_0_part8_check_10
    · exact packed_4_0_part8_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part8_checked
end Erdos151.Order67.RankTwelveSupport
