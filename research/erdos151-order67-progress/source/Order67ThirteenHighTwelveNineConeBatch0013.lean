import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_13_rows : Array Nat := #[0,0,0,0,384,384,384,112,112]
private def nine_13_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_13_picks_0_checked : nine_13_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_13_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_13_picks_8_checked : nine_13_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_13_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_13_picks_16_checked : nine_13_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_13_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (143,10), (271,10), (391,10)]
private theorem nine_13_picks_24_checked : nine_13_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_13_picks_32 : List (Nat × Nat) := [(395,10), (397,10), (398,10), (399,10)]
private theorem nine_13_picks_32_checked : nine_13_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_13_record : NineConeRecord := ⟨nine_13_rows,nine_13_picks_0 ++ nine_13_picks_8 ++ nine_13_picks_16 ++ nine_13_picks_24 ++ nine_13_picks_32⟩

private def nine_14_rows : Array Nat := #[0,0,0,16,8,64,32,256,128]
private def nine_14_picks_0 : List (Nat × Nat) := [(47,10), (55,10), (79,10), (87,10), (143,10), (151,10), (167,10), (171,10)]
private theorem nine_14_picks_0_checked : nine_14_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_picks_8 : List (Nat × Nat) := [(173,10), (174,10), (175,10), (179,10), (181,10), (182,10), (183,10), (199,10)]
private theorem nine_14_picks_8_checked : nine_14_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_picks_16 : List (Nat × Nat) := [(203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10), (215,10)]
private theorem nine_14_picks_16_checked : nine_14_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_picks_24 : List (Nat × Nat) := [(271,10), (279,10), (295,10), (299,10), (301,10), (302,10), (303,10), (307,10)]
private theorem nine_14_picks_24_checked : nine_14_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_picks_32 : List (Nat × Nat) := [(309,10), (310,10), (311,10), (327,10), (331,10), (333,10), (334,10), (335,10)]
private theorem nine_14_picks_32_checked : nine_14_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_picks_40 : List (Nat × Nat) := [(339,10), (341,10), (342,10), (343,10)]
private theorem nine_14_picks_40_checked : nine_14_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_14_record : NineConeRecord := ⟨nine_14_rows,nine_14_picks_0 ++ nine_14_picks_8 ++ nine_14_picks_16 ++ nine_14_picks_24 ++ nine_14_picks_32 ++ nine_14_picks_40⟩
private theorem nine_13_valid : (nine_13_record.rows == nineExpectedRows 13 && nineRecordCovers nine_13_record && nineRecordReplays nine_13_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_13_picks_0 ++ nine_13_picks_8 ++ nine_13_picks_16 ++ nine_13_picks_24 ++ nine_13_picks_32).all (fun z => positiveTraceRejected (nineDirectRows nine_13_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_13_picks_0_checked, nine_13_picks_8_checked, nine_13_picks_16_checked, nine_13_picks_24_checked, nine_13_picks_32_checked,Bool.true_and]
private theorem nine_14_valid : (nine_14_record.rows == nineExpectedRows 14 && nineRecordCovers nine_14_record && nineRecordReplays nine_14_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_14_picks_0 ++ nine_14_picks_8 ++ nine_14_picks_16 ++ nine_14_picks_24 ++ nine_14_picks_32 ++ nine_14_picks_40).all (fun z => positiveTraceRejected (nineDirectRows nine_14_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_14_picks_0_checked, nine_14_picks_8_checked, nine_14_picks_16_checked, nine_14_picks_24_checked, nine_14_picks_32_checked, nine_14_picks_40_checked,Bool.true_and]

private def nine_block_13_items : Array NineConeRecord := #[nine_13_record, nine_14_record]
theorem nine_block_13_15_covered : NineCovered 13 15 := by
  apply nine_covered_of_block 13 15 nine_block_13_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_13_valid
  · exact nine_14_valid

#print axioms nine_block_13_15_covered
end Erdos151.Order67.RankTwelveSupport
