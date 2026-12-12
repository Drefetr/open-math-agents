import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_10_rows : Array Nat := #[0,0,0,0,128,256,256,272,224]
private def nine_10_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_10_picks_0_checked : nine_10_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_10_picks_8_checked : nine_10_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_10_picks_16_checked : nine_10_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (143,10), (167,10), (171,10)]
private theorem nine_10_picks_24_checked : nine_10_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_32 : List (Nat × Nat) := [(173,10), (174,10), (175,10), (199,10), (203,10), (205,10), (206,10), (207,10)]
private theorem nine_10_picks_32_checked : nine_10_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_40 : List (Nat × Nat) := [(227,10), (229,10), (230,10), (231,10), (233,10), (234,10), (235,10), (236,10)]
private theorem nine_10_picks_40_checked : nine_10_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_48 : List (Nat × Nat) := [(237,10), (238,10), (239,10), (271,10), (279,10), (283,10), (285,10), (286,10)]
private theorem nine_10_picks_48_checked : nine_10_picks_48.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_picks_56 : List (Nat × Nat) := [(287,10)]
private theorem nine_10_picks_56_checked : nine_10_picks_56.all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_10_record : NineConeRecord := ⟨nine_10_rows,nine_10_picks_0 ++ nine_10_picks_8 ++ nine_10_picks_16 ++ nine_10_picks_24 ++ nine_10_picks_32 ++ nine_10_picks_40 ++ nine_10_picks_48 ++ nine_10_picks_56⟩
private theorem nine_10_valid : (nine_10_record.rows == nineExpectedRows 10 && nineRecordCovers nine_10_record && nineRecordReplays nine_10_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_10_picks_0 ++ nine_10_picks_8 ++ nine_10_picks_16 ++ nine_10_picks_24 ++ nine_10_picks_32 ++ nine_10_picks_40 ++ nine_10_picks_48 ++ nine_10_picks_56).all (fun z => positiveTraceRejected (nineDirectRows nine_10_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_10_picks_0_checked, nine_10_picks_8_checked, nine_10_picks_16_checked, nine_10_picks_24_checked, nine_10_picks_32_checked, nine_10_picks_40_checked, nine_10_picks_48_checked, nine_10_picks_56_checked,Bool.true_and]

private def nine_block_10_items : Array NineConeRecord := #[nine_10_record]
theorem nine_block_10_11_covered : NineCovered 10 11 := by
  apply nine_covered_of_block 10 11 nine_block_10_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 1 := List.mem_range.mp hj
  interval_cases j
  · exact nine_10_valid

#print axioms nine_block_10_11_covered
end Erdos151.Order67.RankTwelveSupport
