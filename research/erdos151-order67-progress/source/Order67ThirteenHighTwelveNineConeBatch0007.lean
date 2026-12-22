import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_7_rows : Array Nat := #[0,0,0,0,32,16,256,256,192]
private def nine_7_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (79,10), (87,10), (91,10), (93,10), (94,10), (95,10)]
private theorem nine_7_picks_0_checked : nine_7_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_8 : List (Nat × Nat) := [(103,10), (107,10), (109,10), (110,10), (111,10), (143,10), (151,10), (155,10)]
private theorem nine_7_picks_8_checked : nine_7_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_16 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (167,10), (171,10), (173,10), (174,10), (175,10)]
private theorem nine_7_picks_16_checked : nine_7_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_24 : List (Nat × Nat) := [(199,10), (203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10)]
private theorem nine_7_picks_24_checked : nine_7_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_32 : List (Nat × Nat) := [(215,10), (217,10), (218,10), (219,10), (220,10), (221,10), (222,10), (223,10)]
private theorem nine_7_picks_32_checked : nine_7_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_40 : List (Nat × Nat) := [(227,10), (229,10), (230,10), (231,10), (233,10), (234,10), (235,10), (236,10)]
private theorem nine_7_picks_40_checked : nine_7_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_48 : List (Nat × Nat) := [(237,10), (238,10), (239,10), (271,10), (279,10), (283,10), (285,10), (286,10)]
private theorem nine_7_picks_48_checked : nine_7_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_picks_56 : List (Nat × Nat) := [(287,10), (295,10), (299,10), (301,10), (302,10), (303,10)]
private theorem nine_7_picks_56_checked : nine_7_picks_56.all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_7_record : NineConeRecord := ⟨nine_7_rows,nine_7_picks_0 ++ nine_7_picks_8 ++ nine_7_picks_16 ++ nine_7_picks_24 ++ nine_7_picks_32 ++ nine_7_picks_40 ++ nine_7_picks_48 ++ nine_7_picks_56⟩
private theorem nine_7_valid : (nine_7_record.rows == nineExpectedRows 7 && nineRecordCovers nine_7_record && nineRecordReplays nine_7_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_7_picks_0 ++ nine_7_picks_8 ++ nine_7_picks_16 ++ nine_7_picks_24 ++ nine_7_picks_32 ++ nine_7_picks_40 ++ nine_7_picks_48 ++ nine_7_picks_56).all (fun z => positiveTraceRejected (nineDirectRows nine_7_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_7_picks_0_checked, nine_7_picks_8_checked, nine_7_picks_16_checked, nine_7_picks_24_checked, nine_7_picks_32_checked, nine_7_picks_40_checked, nine_7_picks_48_checked, nine_7_picks_56_checked,Bool.true_and]

private def nine_block_7_items : Array NineConeRecord := #[nine_7_record]
theorem nine_block_7_8_covered : NineCovered 7 8 := by
  apply nine_covered_of_block 7 8 nine_block_7_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 1 := List.mem_range.mp hj
  interval_cases j
  · exact nine_7_valid

#print axioms nine_block_7_8_covered
end Erdos151.Order67.RankTwelveSupport
