import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_8_rows : Array Nat := #[0,0,0,0,64,128,272,288,192]
private def nine_8_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_8_picks_0_checked : nine_8_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_picks_8 : List (Nat × Nat) := [(103,10), (107,10), (109,10), (110,10), (111,10), (143,10), (151,10), (155,10)]
private theorem nine_8_picks_8_checked : nine_8_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_picks_16 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (199,10), (203,10), (205,10), (206,10), (207,10)]
private theorem nine_8_picks_16_checked : nine_8_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_picks_24 : List (Nat × Nat) := [(271,10), (279,10), (283,10), (285,10), (286,10), (287,10), (295,10), (299,10)]
private theorem nine_8_picks_24_checked : nine_8_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_picks_32 : List (Nat × Nat) := [(301,10), (302,10), (303,10), (307,10), (309,10), (310,10), (311,10), (313,10)]
private theorem nine_8_picks_32_checked : nine_8_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_picks_40 : List (Nat × Nat) := [(314,10), (315,10), (316,10), (317,10), (318,10), (319,10)]
private theorem nine_8_picks_40_checked : nine_8_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_8_record : NineConeRecord := ⟨nine_8_rows,nine_8_picks_0 ++ nine_8_picks_8 ++ nine_8_picks_16 ++ nine_8_picks_24 ++ nine_8_picks_32 ++ nine_8_picks_40⟩

private def nine_9_record : NineConeRecord := ⟨#[0,0,0,0,96,144,272,288,192],[(31,10), (47,10), (79,10), (103,10), (107,10), (109,10), (110,10), (111,10), (143,10), (151,10), (155,10), (157,10), (158,10), (159,10), (199,10), (203,10), (205,10), (206,10), (207,10), (271,10), (279,10), (283,10), (285,10), (286,10), (287,10), (295,10), (299,10), (301,10), (302,10), (303,10)]⟩
private theorem nine_8_valid : (nine_8_record.rows == nineExpectedRows 8 && nineRecordCovers nine_8_record && nineRecordReplays nine_8_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_8_picks_0 ++ nine_8_picks_8 ++ nine_8_picks_16 ++ nine_8_picks_24 ++ nine_8_picks_32 ++ nine_8_picks_40).all (fun z => positiveTraceRejected (nineDirectRows nine_8_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_8_picks_0_checked, nine_8_picks_8_checked, nine_8_picks_16_checked, nine_8_picks_24_checked, nine_8_picks_32_checked, nine_8_picks_40_checked,Bool.true_and]
private theorem nine_9_valid : (nine_9_record.rows == nineExpectedRows 9 && nineRecordCovers nine_9_record && nineRecordReplays nine_9_record) = true := by decide +kernel

private def nine_block_8_items : Array NineConeRecord := #[nine_8_record, nine_9_record]
theorem nine_block_8_10_covered : NineCovered 8 10 := by
  apply nine_covered_of_block 8 10 nine_block_8_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_8_valid
  · exact nine_9_valid

#print axioms nine_block_8_10_covered
end Erdos151.Order67.RankTwelveSupport
