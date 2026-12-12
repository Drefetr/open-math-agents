import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_28_record : NineConeRecord := ⟨#[0,0,0,128,256,192,288,296,208],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10), (87,10), (91,10), (93,10), (94,10), (95,10), (151,10), (199,10), (211,10), (213,10), (214,10), (215,10), (271,10), (295,10), (299,10), (301,10), (302,10), (303,10)]⟩

private def nine_29_rows : Array Nat := #[0,0,0,128,256,256,256,264,240]
private def nine_29_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_29_picks_0_checked : nine_29_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_29_picks_8_checked : nine_29_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_29_picks_16_checked : nine_29_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (151,10), (167,10), (179,10)]
private theorem nine_29_picks_24_checked : nine_29_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_32 : List (Nat × Nat) := [(181,10), (182,10), (183,10), (199,10), (211,10), (213,10), (214,10), (215,10)]
private theorem nine_29_picks_32_checked : nine_29_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_40 : List (Nat × Nat) := [(227,10), (229,10), (230,10), (231,10), (241,10), (242,10), (243,10), (244,10)]
private theorem nine_29_picks_40_checked : nine_29_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_picks_48 : List (Nat × Nat) := [(245,10), (246,10), (247,10), (271,10)]
private theorem nine_29_picks_48_checked : nine_29_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_29_record : NineConeRecord := ⟨nine_29_rows,nine_29_picks_0 ++ nine_29_picks_8 ++ nine_29_picks_16 ++ nine_29_picks_24 ++ nine_29_picks_32 ++ nine_29_picks_40 ++ nine_29_picks_48⟩
private theorem nine_28_valid : (nine_28_record.rows == nineExpectedRows 28 && nineRecordCovers nine_28_record && nineRecordReplays nine_28_record) = true := by decide +kernel
private theorem nine_29_valid : (nine_29_record.rows == nineExpectedRows 29 && nineRecordCovers nine_29_record && nineRecordReplays nine_29_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_29_picks_0 ++ nine_29_picks_8 ++ nine_29_picks_16 ++ nine_29_picks_24 ++ nine_29_picks_32 ++ nine_29_picks_40 ++ nine_29_picks_48).all (fun z => positiveTraceRejected (nineDirectRows nine_29_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_29_picks_0_checked, nine_29_picks_8_checked, nine_29_picks_16_checked, nine_29_picks_24_checked, nine_29_picks_32_checked, nine_29_picks_40_checked, nine_29_picks_48_checked,Bool.true_and]

private def nine_block_28_items : Array NineConeRecord := #[nine_28_record, nine_29_record]
theorem nine_block_28_30_covered : NineCovered 28 30 := by
  apply nine_covered_of_block 28 30 nine_block_28_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_28_valid
  · exact nine_29_valid

#print axioms nine_block_28_30_covered
end Erdos151.Order67.RankTwelveSupport
