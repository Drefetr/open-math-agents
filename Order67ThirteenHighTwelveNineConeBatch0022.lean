import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_22_rows : Array Nat := #[0,0,0,64,256,256,136,320,176]
private def nine_22_picks_0 : List (Nat × Nat) := [(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (87,10)]
private theorem nine_22_picks_0_checked : nine_22_picks_0.all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_22_picks_8 : List (Nat × Nat) := [(103,10), (115,10), (117,10), (118,10), (119,10), (143,10), (151,10), (155,10)]
private theorem nine_22_picks_8_checked : nine_22_picks_8.all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_22_picks_16 : List (Nat × Nat) := [(157,10), (158,10), (159,10), (167,10), (171,10), (173,10), (174,10), (175,10)]
private theorem nine_22_picks_16_checked : nine_22_picks_16.all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_22_picks_24 : List (Nat × Nat) := [(179,10), (181,10), (182,10), (183,10), (185,10), (186,10), (187,10), (188,10)]
private theorem nine_22_picks_24_checked : nine_22_picks_24.all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_22_picks_32 : List (Nat × Nat) := [(189,10), (190,10), (191,10), (271,10), (327,10)]
private theorem nine_22_picks_32_checked : nine_22_picks_32.all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true := by decide +kernel
private def nine_22_record : NineConeRecord := ⟨nine_22_rows,nine_22_picks_0 ++ nine_22_picks_8 ++ nine_22_picks_16 ++ nine_22_picks_24 ++ nine_22_picks_32⟩

private def nine_23_record : NineConeRecord := ⟨#[0,0,0,64,384,384,392,112,112],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (87,10), (103,10), (115,10), (117,10), (118,10), (119,10), (143,10), (271,10), (391,10), (395,10), (397,10), (398,10), (399,10)]⟩

private def nine_24_record : NineConeRecord := ⟨#[0,0,0,96,384,392,392,112,112],[(31,10), (55,10), (87,10), (103,10), (115,10), (117,10), (118,10), (119,10), (143,10), (271,10), (391,10), (395,10), (397,10), (398,10), (399,10)]⟩

private def nine_25_record : NineConeRecord := ⟨#[0,0,0,112,392,392,392,112,112],[(55,10), (87,10), (103,10), (115,10), (117,10), (118,10), (119,10), (143,10), (271,10), (391,10), (395,10), (397,10), (398,10), (399,10)]⟩
private theorem nine_22_valid : (nine_22_record.rows == nineExpectedRows 22 && nineRecordCovers nine_22_record && nineRecordReplays nine_22_record) = true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by decide +kernel,?_⟩
  change (nine_22_picks_0 ++ nine_22_picks_8 ++ nine_22_picks_16 ++ nine_22_picks_24 ++ nine_22_picks_32).all (fun z => positiveTraceRejected (nineDirectRows nine_22_rows z.1) 3584 12 (packedSteps 4 z.2)) = true
  simp only [List.all_append,nine_22_picks_0_checked, nine_22_picks_8_checked, nine_22_picks_16_checked, nine_22_picks_24_checked, nine_22_picks_32_checked,Bool.true_and]
private theorem nine_23_valid : (nine_23_record.rows == nineExpectedRows 23 && nineRecordCovers nine_23_record && nineRecordReplays nine_23_record) = true := by decide +kernel
private theorem nine_24_valid : (nine_24_record.rows == nineExpectedRows 24 && nineRecordCovers nine_24_record && nineRecordReplays nine_24_record) = true := by decide +kernel
private theorem nine_25_valid : (nine_25_record.rows == nineExpectedRows 25 && nineRecordCovers nine_25_record && nineRecordReplays nine_25_record) = true := by decide +kernel

private def nine_block_22_items : Array NineConeRecord := #[nine_22_record, nine_23_record, nine_24_record, nine_25_record]
theorem nine_block_22_26_covered : NineCovered 22 26 := by
  apply nine_covered_of_block 22 26 nine_block_22_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 4 := List.mem_range.mp hj
  interval_cases j
  · exact nine_22_valid
  · exact nine_23_valid
  · exact nine_24_valid
  · exact nine_25_valid

#print axioms nine_block_22_26_covered
end Erdos151.Order67.RankTwelveSupport
