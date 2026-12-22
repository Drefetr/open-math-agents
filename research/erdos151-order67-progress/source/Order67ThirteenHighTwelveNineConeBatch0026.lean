import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_26_rows : Array Nat := #[0,0,0,128,128,256,256,24,96]
private def nine_26_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_26_picks_0_checked : nine_26_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_26_picks_8_checked : nine_26_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_26_picks_16_checked : nine_26_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (167,10), (199,10), (227,10)]
private theorem nine_26_picks_24_checked : nine_26_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_picks_32 : List (Nat × Nat) := [(229,10), (230,10), (231,10), (271,10), (279,10), (283,10), (285,10), (286,10)]
private theorem nine_26_picks_32_checked : nine_26_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_picks_40 : List (Nat × Nat) := [(287,10), (391,10)]
private theorem nine_26_picks_40_checked : nine_26_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_26_record : NineConeRecord := ⟨nine_26_rows,nine_26_picks_0 ++ nine_26_picks_8 ++ nine_26_picks_16 ++ nine_26_picks_24 ++ nine_26_picks_32 ++ nine_26_picks_40⟩

private def nine_27_rows : Array Nat := #[0,0,0,128,128,256,256,280,224]
private def nine_27_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10)]
private theorem nine_27_picks_0_checked : nine_27_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_picks_8 : List (Nat × Nat) := [(87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10)]
private theorem nine_27_picks_8_checked : nine_27_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_picks_16 : List (Nat × Nat) := [(110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10)]
private theorem nine_27_picks_16_checked : nine_27_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_picks_24 : List (Nat × Nat) := [(123,10), (124,10), (125,10), (126,10), (127,10), (167,10), (199,10), (227,10)]
private theorem nine_27_picks_24_checked : nine_27_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_picks_32 : List (Nat × Nat) := [(229,10), (230,10), (231,10), (271,10), (279,10), (283,10), (285,10), (286,10)]
private theorem nine_27_picks_32_checked : nine_27_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_picks_40 : List (Nat × Nat) := [(287,10)]
private theorem nine_27_picks_40_checked : nine_27_picks_40.all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_27_record : NineConeRecord := ⟨nine_27_rows,nine_27_picks_0 ++ nine_27_picks_8 ++ nine_27_picks_16 ++ nine_27_picks_24 ++ nine_27_picks_32 ++ nine_27_picks_40⟩
private theorem nine_26_valid : (nine_26_record.rows == nineExpectedRows 26 && nineRecordCovers nine_26_record && nineRecordReplays nine_26_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_26_picks_0 ++ nine_26_picks_8 ++ nine_26_picks_16 ++ nine_26_picks_24 ++ nine_26_picks_32 ++ nine_26_picks_40).all (fun z => positiveTraceRejected (nineDirectRows nine_26_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_26_picks_0_checked, nine_26_picks_8_checked, nine_26_picks_16_checked, nine_26_picks_24_checked, nine_26_picks_32_checked, nine_26_picks_40_checked,Bool.true_and]
private theorem nine_27_valid : (nine_27_record.rows == nineExpectedRows 27 && nineRecordCovers nine_27_record && nineRecordReplays nine_27_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_27_picks_0 ++ nine_27_picks_8 ++ nine_27_picks_16 ++ nine_27_picks_24 ++ nine_27_picks_32 ++ nine_27_picks_40).all (fun z => positiveTraceRejected (nineDirectRows nine_27_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_27_picks_0_checked, nine_27_picks_8_checked, nine_27_picks_16_checked, nine_27_picks_24_checked, nine_27_picks_32_checked, nine_27_picks_40_checked,Bool.true_and]

private def nine_block_26_items : Array NineConeRecord := #[nine_26_record, nine_27_record]
theorem nine_block_26_28_covered : NineCovered 26 28 := by
  apply nine_covered_of_block 26 28 nine_block_26_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 2 := List.mem_range.mp hj
  interval_cases j
  · exact nine_26_valid
  · exact nine_27_valid

#print axioms nine_block_26_28_covered
end Erdos151.Order67.RankTwelveSupport
