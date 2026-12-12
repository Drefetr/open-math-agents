import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_17_rows : Array Nat := #[0,0,0,16,8,256,256,256,224]
private def nine_17_picks_0 : List (Nat × Nat) := [(47,10), (55,10), (79,10), (87,10), (103,10), (107,10), (109,10), (110,10)]
private theorem nine_17_picks_0_checked : nine_17_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_8 : List (Nat × Nat) := [(111,10), (115,10), (117,10), (118,10), (119,10), (143,10), (151,10), (167,10)]
private theorem nine_17_picks_8_checked : nine_17_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_16 : List (Nat × Nat) := [(171,10), (173,10), (174,10), (175,10), (179,10), (181,10), (182,10), (183,10)]
private theorem nine_17_picks_16_checked : nine_17_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_24 : List (Nat × Nat) := [(199,10), (203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10)]
private theorem nine_17_picks_24_checked : nine_17_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_32 : List (Nat × Nat) := [(215,10), (227,10), (229,10), (230,10), (231,10), (233,10), (234,10), (235,10)]
private theorem nine_17_picks_32_checked : nine_17_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_40 : List (Nat × Nat) := [(236,10), (237,10), (238,10), (239,10), (241,10), (242,10), (243,10), (244,10)]
private theorem nine_17_picks_40_checked : nine_17_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_picks_48 : List (Nat × Nat) := [(245,10), (246,10), (247,10), (271,10), (279,10)]
private theorem nine_17_picks_48_checked : nine_17_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_17_record : NineConeRecord := ⟨nine_17_rows,nine_17_picks_0 ++ nine_17_picks_8 ++ nine_17_picks_16 ++ nine_17_picks_24 ++ nine_17_picks_32 ++ nine_17_picks_40 ++ nine_17_picks_48⟩

private def nine_18_record : NineConeRecord := ⟨#[0,0,0,16,264,192,288,288,208],[(47,10), (55,10), (79,10), (87,10), (143,10), (151,10), (199,10), (203,10), (205,10), (206,10), (207,10), (211,10), (213,10), (214,10), (215,10), (271,10), (295,10), (299,10), (301,10), (302,10), (303,10)]⟩
private theorem nine_17_valid : (nine_17_record.rows == nineExpectedRows 17 && nineRecordCovers nine_17_record && nineRecordReplays nine_17_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_17_picks_0 ++ nine_17_picks_8 ++ nine_17_picks_16 ++ nine_17_picks_24 ++ nine_17_picks_32 ++ nine_17_picks_40 ++ nine_17_picks_48).all (fun z => positiveTraceRejected (nineDirectRows nine_17_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_17_picks_0_checked, nine_17_picks_8_checked, nine_17_picks_16_checked, nine_17_picks_24_checked, nine_17_picks_32_checked, nine_17_picks_40_checked, nine_17_picks_48_checked,Bool.true_and]
private theorem nine_18_valid : (nine_18_record.rows == nineExpectedRows 18 && nineRecordCovers nine_18_record && nineRecordReplays nine_18_record) = true := by decide +kernel

private def nine_block_17_items : Array NineConeRecord := #[nine_17_record, nine_18_record]
theorem nine_block_17_19_covered : NineCovered 17 19 := by
  apply nine_covered_of_block 17 19 nine_block_17_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_17_valid
  · exact nine_18_valid

#print axioms nine_block_17_19_covered
end Erdos151.Order67.RankTwelveSupport
