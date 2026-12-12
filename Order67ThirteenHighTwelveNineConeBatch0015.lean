import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_15_rows : Array Nat := #[0,0,0,16,8,128,256,288,192]
private def nine_15_picks_0 : List (Nat × Nat) := [(47,10), (55,10), (79,10), (87,10), (103,10), (107,10), (109,10), (110,10)]
private theorem nine_15_picks_0_checked : nine_15_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_15_picks_8 : List (Nat × Nat) := [(111,10), (115,10), (117,10), (118,10), (119,10), (143,10), (151,10), (199,10)]
private theorem nine_15_picks_8_checked : nine_15_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_15_picks_16 : List (Nat × Nat) := [(203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10), (215,10)]
private theorem nine_15_picks_16_checked : nine_15_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_15_picks_24 : List (Nat × Nat) := [(271,10), (279,10), (295,10), (299,10), (301,10), (302,10), (303,10), (307,10)]
private theorem nine_15_picks_24_checked : nine_15_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_15_picks_32 : List (Nat × Nat) := [(309,10), (310,10), (311,10)]
private theorem nine_15_picks_32_checked : nine_15_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_15_record : NineConeRecord := ⟨nine_15_rows,nine_15_picks_0 ++ nine_15_picks_8 ++ nine_15_picks_16 ++ nine_15_picks_24 ++ nine_15_picks_32⟩

private def nine_16_record : NineConeRecord := ⟨#[0,0,0,16,8,192,288,288,192],[(47,10), (55,10), (79,10), (87,10), (143,10), (151,10), (199,10), (203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10), (215,10), (271,10), (279,10), (295,10), (299,10), (301,10), (302,10), (303,10), (307,10), (309,10), (310,10), (311,10)]⟩
private theorem nine_15_valid : (nine_15_record.rows == nineExpectedRows 15 && nineRecordCovers nine_15_record && nineRecordReplays nine_15_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_15_picks_0 ++ nine_15_picks_8 ++ nine_15_picks_16 ++ nine_15_picks_24 ++ nine_15_picks_32).all (fun z => positiveTraceRejected (nineDirectRows nine_15_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_15_picks_0_checked, nine_15_picks_8_checked, nine_15_picks_16_checked, nine_15_picks_24_checked, nine_15_picks_32_checked,Bool.true_and]
private theorem nine_16_valid : (nine_16_record.rows == nineExpectedRows 16 && nineRecordCovers nine_16_record && nineRecordReplays nine_16_record) = true := by decide +kernel

private def nine_block_15_items : Array NineConeRecord := #[nine_15_record, nine_16_record]
theorem nine_block_15_17_covered : NineCovered 15 17 := by
  apply nine_covered_of_block 15 17 nine_block_15_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_15_valid
  · exact nine_16_valid

#print axioms nine_block_15_17_covered
end Erdos151.Order67.RankTwelveSupport
