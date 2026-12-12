import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_1892_record : NineConeRecord := ⟨#[384,448,448,448,448,448,62,63,63],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,13), (63,10)]⟩

private def nine_1893_record : NineConeRecord := ⟨#[388,392,113,114,396,396,396,115,115],[(115,10)]⟩

private def nine_1894_record : NineConeRecord := ⟨#[448,60,450,450,450,450,61,61,61],[(61,10)]⟩

private def nine_1895_record : NineConeRecord := ⟨#[448,448,448,448,448,448,63,63,63],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10)]⟩

private def nine_1896_record : NineConeRecord := ⟨#[480,480,480,480,480,31,31,31,31],[(31,10)]⟩
private theorem nine_1892_valid : (nine_1892_record.rows == nineExpectedRows 1892 && nineRecordCovers nine_1892_record && nineRecordReplays nine_1892_record) = true := by decide +kernel
private theorem nine_1893_valid : (nine_1893_record.rows == nineExpectedRows 1893 && nineRecordCovers nine_1893_record && nineRecordReplays nine_1893_record) = true := by decide +kernel
private theorem nine_1894_valid : (nine_1894_record.rows == nineExpectedRows 1894 && nineRecordCovers nine_1894_record && nineRecordReplays nine_1894_record) = true := by decide +kernel
private theorem nine_1895_valid : (nine_1895_record.rows == nineExpectedRows 1895 && nineRecordCovers nine_1895_record && nineRecordReplays nine_1895_record) = true := by decide +kernel
private theorem nine_1896_valid : (nine_1896_record.rows == nineExpectedRows 1896 && nineRecordCovers nine_1896_record && nineRecordReplays nine_1896_record) = true := by decide +kernel

private def nine_block_1892_items : Array NineConeRecord := #[nine_1892_record, nine_1893_record, nine_1894_record, nine_1895_record, nine_1896_record]
theorem nine_block_1892_1897_covered : NineCovered 1892 1897 := by
  apply nine_covered_of_block 1892 1897 nine_block_1892_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 5 := List.mem_range.mp hj
  interval_cases j
  · exact nine_1892_valid
  · exact nine_1893_valid
  · exact nine_1894_valid
  · exact nine_1895_valid
  · exact nine_1896_valid

#print axioms nine_block_1892_1897_covered
end Erdos151.Order67.RankTwelveSupport
