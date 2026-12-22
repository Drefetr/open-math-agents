import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_19_record : NineConeRecord := ⟨#[0,0,0,32,64,136,272,288,192],[(31,10), (55,10), (79,10), (103,10), (143,10), (151,10), (155,10), (157,10), (158,10), (159,10), (199,10), (203,10), (205,10), (206,10), (207,10), (271,10), (279,10), (283,10), (285,10), (286,10), (287,10), (295,10), (307,10), (309,10), (310,10), (311,10)]⟩

private def nine_20_record : NineConeRecord := ⟨#[0,0,0,48,72,136,272,288,192],[(55,164), (79,165), (103,10), (143,165), (151,10), (199,165), (203,13), (205,13), (206,13), (207,165), (271,10), (279,164), (295,164), (307,13), (309,13), (310,13), (311,164)]⟩

private def nine_21_record : NineConeRecord := ⟨#[0,0,0,64,128,256,264,272,224],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (87,10), (103,10), (115,10), (117,10), (118,10), (119,10), (143,10), (167,10), (171,10), (173,10), (174,10), (175,10), (199,10), (227,10), (229,10), (230,10), (231,10), (271,10), (279,10), (283,10), (285,10), (286,10), (287,10)]⟩
private theorem nine_19_valid : (nine_19_record.rows == nineExpectedRows 19 && nineRecordCovers nine_19_record && nineRecordReplays nine_19_record) = true := by decide +kernel
private theorem nine_20_valid : (nine_20_record.rows == nineExpectedRows 20 && nineRecordCovers nine_20_record && nineRecordReplays nine_20_record) = true := by decide +kernel
private theorem nine_21_valid : (nine_21_record.rows == nineExpectedRows 21 && nineRecordCovers nine_21_record && nineRecordReplays nine_21_record) = true := by decide +kernel

private def nine_block_19_items : Array NineConeRecord := #[nine_19_record, nine_20_record, nine_21_record]
theorem nine_block_19_22_covered : NineCovered 19 22 := by
  apply nine_covered_of_block 19 22 nine_block_19_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 3 := List.mem_range.mp hj
  interval_cases j
  · exact nine_19_valid
  · exact nine_20_valid
  · exact nine_21_valid

#print axioms nine_block_19_22_covered
end Erdos151.Order67.RankTwelveSupport
