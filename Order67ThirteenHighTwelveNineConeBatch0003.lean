import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_3_rows : Array Nat := #[0,0,0,0,0,64,32,256,128]
private def nine_3_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_3_picks_0_checked : nine_3_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (143,10), (151,10), (155,10)]
private theorem nine_3_picks_8_checked : nine_3_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_16 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (167,10), (171,10), (173,10), (174,10), (175,10)]
private theorem nine_3_picks_16_checked : nine_3_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_24 : List (Nat × Nat) := [(179,10), (181,10), (182,10), (183,10), (185,10), (186,10), (187,10), (188,10)]
private theorem nine_3_picks_24_checked : nine_3_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_32 : List (Nat × Nat) := [(189,10), (190,10), (191,10), (199,10), (203,10), (205,10), (206,10), (207,10)]
private theorem nine_3_picks_32_checked : nine_3_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_40 : List (Nat × Nat) := [(211,10), (213,10), (214,10), (215,10), (217,10), (218,10), (219,10), (220,10)]
private theorem nine_3_picks_40_checked : nine_3_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_48 : List (Nat × Nat) := [(221,10), (222,10), (223,10), (271,10), (279,10), (283,10), (285,10), (286,10)]
private theorem nine_3_picks_48_checked : nine_3_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_56 : List (Nat × Nat) := [(287,10), (295,10), (299,10), (301,10), (302,10), (303,10), (307,10), (309,10)]
private theorem nine_3_picks_56_checked : nine_3_picks_56.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_64 : List (Nat × Nat) := [(310,10), (311,10), (313,10), (314,10), (315,10), (316,10), (317,10), (318,10)]
private theorem nine_3_picks_64_checked : nine_3_picks_64.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_72 : List (Nat × Nat) := [(319,10), (327,10), (331,10), (333,10), (334,10), (335,10), (339,10), (341,10)]
private theorem nine_3_picks_72_checked : nine_3_picks_72.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_80 : List (Nat × Nat) := [(342,10), (343,10), (345,10), (346,10), (347,10), (348,10), (349,10), (350,10)]
private theorem nine_3_picks_80_checked : nine_3_picks_80.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_picks_88 : List (Nat × Nat) := [(351,10)]
private theorem nine_3_picks_88_checked : nine_3_picks_88.all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_3_record : NineConeRecord := ⟨nine_3_rows,nine_3_picks_0 ++ nine_3_picks_8 ++ nine_3_picks_16 ++ nine_3_picks_24 ++ nine_3_picks_32 ++ nine_3_picks_40 ++ nine_3_picks_48 ++ nine_3_picks_56 ++ nine_3_picks_64 ++ nine_3_picks_72 ++ nine_3_picks_80 ++ nine_3_picks_88⟩
private theorem nine_3_valid : (nine_3_record.rows == nineExpectedRows 3 && nineRecordCovers nine_3_record && nineRecordReplays nine_3_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_3_picks_0 ++ nine_3_picks_8 ++ nine_3_picks_16 ++ nine_3_picks_24 ++ nine_3_picks_32 ++ nine_3_picks_40 ++ nine_3_picks_48 ++ nine_3_picks_56 ++ nine_3_picks_64 ++ nine_3_picks_72 ++ nine_3_picks_80 ++ nine_3_picks_88).all (fun z => positiveTraceRejected (nineDirectRows nine_3_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_3_picks_0_checked, nine_3_picks_8_checked, nine_3_picks_16_checked, nine_3_picks_24_checked, nine_3_picks_32_checked, nine_3_picks_40_checked, nine_3_picks_48_checked, nine_3_picks_56_checked, nine_3_picks_64_checked, nine_3_picks_72_checked, nine_3_picks_80_checked, nine_3_picks_88_checked,Bool.true_and]

private def nine_block_3_items : Array NineConeRecord := #[nine_3_record]
theorem nine_block_3_4_covered : NineCovered 3 4 := by
  apply nine_covered_of_block 3 4 nine_block_3_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 1 := List.mem_range.mp hj
  interval_cases j
  · exact nine_3_valid

#print axioms nine_block_3_4_covered
end Erdos151.Order67.RankTwelveSupport
