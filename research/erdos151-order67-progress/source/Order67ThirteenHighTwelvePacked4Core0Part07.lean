import Order67ThirteenHighTwelvePackedCut

/-! Kernel replays of the proposed traces for one omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private def packed_4_0_part7_rows_0 : List (Nat × Nat) := [(12442656639041,2), (12442658736193,2), (12446953703489,2), (12442656639008,2), (12442658803777,3), (12447092183105,4), (12442658803841,3), (12446953771137,3), (12442658803744,3), (12447092183169,4), (12447092314241,4), (12447092183072,4)]

private theorem packed_4_0_part7_check_0 :
    packed_4_0_part7_rows_0.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_1 : List (Nat × Nat) := [(13542100075553,1), (13542101157921,2), (13542170429473,3), (13546603808801,4), (14641611703329,1), (14641612751905,1), (14641679860769,1), (14645974828065,1), (14641611703328,1), (14641612785697,2), (14641682057249,3), (14646115436577,4)]

private theorem packed_4_0_part7_check_1 :
    packed_4_0_part7_rows_1.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_2 : List (Nat × Nat) := [(14641612785729,2), (14641679894593,2), (14645974861889,2), (14641612785696,2), (14641682057281,3), (14646115436609,4), (14641682059329,3), (14645977026625,3), (14641682057248,3), (14646115438657,4), (14646115569729,4), (14646115436576,4)]

private theorem packed_4_0_part7_check_2 :
    packed_4_0_part7_rows_2.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_3 : List (Nat × Nat) := [(15741089776673,1), (15741123331105,1), (15741190439969,1), (15745485407265,1), (15741089776672,1), (15741124412449,2), (15741193684001,3), (15745627063329,4), (15741124413473,2), (15741191522337,2), (15745486489633,2), (15741124412448,2)]

private theorem packed_4_0_part7_check_3 :
    packed_4_0_part7_rows_3.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_4 : List (Nat × Nat) := [(15741193685025,3), (15745627064353,4), (15741193687073,3), (15745488654369,3), (15741193684000,3), (15745627066401,4), (15745627197473,4), (15745627063328,4), (12477015295009,5), (12477016343585,12), (12477018440737,12), (12481313408033,12)]

private theorem packed_4_0_part7_check_4 :
    packed_4_0_part7_rows_4.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_5 : List (Nat × Nat) := [(12477015295008,6), (12477016376353,1), (12477018473505,1), (12481313440801,1), (12477016343584,1), (12477018539041,1), (12481313506337,1), (12477018440736,1), (12481447724065,1), (12481313408032,1), (12477015294976,1), (12477016377377,2)]

private theorem packed_4_0_part7_check_5 :
    packed_4_0_part7_rows_5.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_6 : List (Nat × Nat) := [(12477018542113,3), (12481451921441,4), (12477016377409,12), (12477018474561,2), (12481313441857,2), (12477016377376,2), (12477018542145,3), (12481451921473,4), (12477018542209,12), (12481313509505,3), (12477018542112,3), (12481451921537,4)]

private theorem packed_4_0_part7_check_6 :
    packed_4_0_part7_rows_6.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_7 : List (Nat × Nat) := [(12481452052609,12), (12481451921440,4), (12477016377410,5), (12477018474562,12), (12481313441858,12), (12477016377408,6), (12477018540098,2), (12481313507394,2), (12477018474560,2), (12481447725122,2), (12481313441856,2), (12477016377344,2)]

private theorem packed_4_0_part7_check_7 :
    packed_4_0_part7_rows_7.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_8 : List (Nat × Nat) := [(12477018542146,3), (12481451921474,4), (12477018542210,12), (12481313509506,3), (12477018542144,3), (12481451921538,4), (12481452052610,12), (12481451921472,4), (12477018542212,12), (12481313509508,12), (12477018542208,12), (12481447727236,3)]

private theorem packed_4_0_part7_check_8 :
    packed_4_0_part7_rows_8.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_9 : List (Nat × Nat) := [(12481313509504,3), (12477018542080,3), (12481451921540,4), (12481452052612,12), (12481451921536,4), (12481452056708,5), (12481452052608,6), (12481451921408,4), (13576459813921,1), (13576460862497,1), (13576527971361,1), (13580822938657,1)]

private theorem packed_4_0_part7_check_9 :
    packed_4_0_part7_rows_9.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_10 : List (Nat × Nat) := [(13576459813920,1), (13576460896289,2), (13576530167841,3), (13580963547169,4), (13576460896321,2), (13576528005185,2), (13580822972481,2), (13576460896288,2), (13576530167873,3), (13580963547201,4), (13576530169921,3), (13580825137217,3)]

private theorem packed_4_0_part7_check_10 :
    packed_4_0_part7_rows_10.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

private def packed_4_0_part7_rows_11 : List (Nat × Nat) := [(13576530167840,3), (13580963549249,4), (13580963680321,4), (13580963547168,4), (14675971441697,5), (14675972490273,12), (14676039599137,12), (14680334566433,9), (14675971441696,6), (14675972523041,1), (14676039631905,1), (14680334599201,1)]

private theorem packed_4_0_part7_check_11 :
    packed_4_0_part7_rows_11.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by decide +kernel

def packed_4_0_part7_blocks : List (List (Nat × Nat)) := [
  packed_4_0_part7_rows_0,
  packed_4_0_part7_rows_1,
  packed_4_0_part7_rows_2,
  packed_4_0_part7_rows_3,
  packed_4_0_part7_rows_4,
  packed_4_0_part7_rows_5,
  packed_4_0_part7_rows_6,
  packed_4_0_part7_rows_7,
  packed_4_0_part7_rows_8,
  packed_4_0_part7_rows_9,
  packed_4_0_part7_rows_10,
  packed_4_0_part7_rows_11]

theorem packed_4_0_part7_checked (s picks : Nat) (hm : (s,picks) ∈ packed_4_0_part7_blocks.flatten) :
    packedCutCheck 4 0 s picks = true := by
  obtain ⟨part,hp,hrow⟩ := List.mem_flatten.mp hm
  have ht : part.all (fun z => packedCutCheck 4 0 z.1 z.2) = true := by
    simp only [packed_4_0_part7_blocks,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact packed_4_0_part7_check_0
    · exact packed_4_0_part7_check_1
    · exact packed_4_0_part7_check_2
    · exact packed_4_0_part7_check_3
    · exact packed_4_0_part7_check_4
    · exact packed_4_0_part7_check_5
    · exact packed_4_0_part7_check_6
    · exact packed_4_0_part7_check_7
    · exact packed_4_0_part7_check_8
    · exact packed_4_0_part7_check_9
    · exact packed_4_0_part7_check_10
    · exact packed_4_0_part7_check_11
  exact List.all_eq_true.mp ht (s,picks) hrow

#print axioms packed_4_0_part7_checked
end Erdos151.Order67.RankTwelveSupport
