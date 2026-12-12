import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_1_part8_rows_0 : List (Nat × Nat) := [(12447087988865,67), (12446953771040,3), (12442658800640,3), (12447092183169,4), (12447087988768,4), (12447092314241,5), (12447092183072,4), (12447087985664,4), (12477015295009,12), (12477016343585,12), (12477018440737,12), (12481313408033,12)]

private theorem packed_4_1_part8_check_0 :
    packed_4_1_part8_rows_0.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_1 : List (Nat × Nat) := [(12477015295008,12), (12477016376353,1), (12477018473505,1), (12481313440801,1), (12477016343584,1), (12477018539041,49), (12481313506337,1), (12477018440736,1), (12481447724065,65), (12481313408032,1), (12477015294976,1), (12477016377377,2)]

private theorem packed_4_1_part8_check_1 :
    packed_4_1_part8_rows_1.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_2 : List (Nat × Nat) := [(12477018540065,3), (12481447725089,4), (12477018542113,3), (12481313509409,3), (12477018539040,3), (12481447727137,4), (12481451921441,7), (12481447724064,4), (12477016377409,12), (12477018474561,2), (12481313441857,2), (12477016377376,2)]

private theorem packed_4_1_part8_check_2 :
    packed_4_1_part8_rows_2.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_3 : List (Nat × Nat) := [(12477018540097,3), (12481447725121,4), (12477018542145,12), (12481313509441,3), (12477018540064,3), (12481447727169,4), (12481451921473,12), (12481447725088,4), (12477018542209,12), (12481313509505,3), (12477018542112,3), (12481447727233,67)]

private theorem packed_4_1_part8_check_3 :
    packed_4_1_part8_rows_3.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_4 : List (Nat × Nat) := [(12481313509408,3), (12477018539008,3), (12481451921537,6), (12481447727136,4), (12481452052609,6), (12481451921440,7), (12481447724032,4), (12477016377410,12), (12477018474562,12), (12481313441858,12), (12477016377408,12), (12477018540098,50)]

private theorem packed_4_1_part8_check_4 :
    packed_4_1_part8_rows_4.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_5 : List (Nat × Nat) := [(12481313507394,2), (12477018474560,2), (12481447725122,66), (12481313441856,2), (12477016377344,2), (12477018542146,3), (12481313509442,3), (12477018540096,3), (12481447727170,4), (12481451921474,7), (12481447725120,4), (12477018542210,12)]

private theorem packed_4_1_part8_check_5 :
    packed_4_1_part8_rows_5.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_6 : List (Nat × Nat) := [(12481313509506,3), (12477018542144,3), (12481447727234,67), (12481313509440,3), (12477018540032,3), (12481451921538,6), (12481447727168,4), (12481452052610,6), (12481451921472,7), (12481447725056,4), (12477018542212,12), (12481313509508,11)]

private theorem packed_4_1_part8_check_6 :
    packed_4_1_part8_rows_6.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_7 : List (Nat × Nat) := [(12477018542208,12), (12481447727236,67), (12481313509504,3), (12477018542080,3), (12481451921540,83), (12481447727232,67), (12481313509376,3), (12477018537984,3), (12481452052612,5), (12481451921536,6), (12481447727104,4), (12481452056708,5)]

private theorem packed_4_1_part8_check_7 :
    packed_4_1_part8_rows_7.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

private def packed_4_1_part8_rows_8 : List (Nat × Nat) := [(12481452052608,6), (12481451921408,7), (12481447723008,4)]

private theorem packed_4_1_part8_check_8 :
    packed_4_1_part8_rows_8.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by decide +kernel

def packed_4_1_part8_blocks : List (List (Nat × Nat)) := [
  packed_4_1_part8_rows_0,
  packed_4_1_part8_rows_1,
  packed_4_1_part8_rows_2,
  packed_4_1_part8_rows_3,
  packed_4_1_part8_rows_4,
  packed_4_1_part8_rows_5,
  packed_4_1_part8_rows_6,
  packed_4_1_part8_rows_7,
  packed_4_1_part8_rows_8]

theorem packed_4_1_part8_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_1_part8_blocks.flatten) :
    packedCutCheck 4 139264 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 139264 z.1 z.2) = true := by
    simp only [packed_4_1_part8_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_1_part8_check_0
    · exact packed_4_1_part8_check_1
    · exact packed_4_1_part8_check_2
    · exact packed_4_1_part8_check_3
    · exact packed_4_1_part8_check_4
    · exact packed_4_1_part8_check_5
    · exact packed_4_1_part8_check_6
    · exact packed_4_1_part8_check_7
    · exact packed_4_1_part8_check_8
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_1_part8_checked
end Erdos151.Order67.RankTwelveSupport
