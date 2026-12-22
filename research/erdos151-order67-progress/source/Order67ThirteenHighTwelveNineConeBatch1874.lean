import Order67ThirteenHighTwelveNineConeBlocks
import Mathlib.Tactic.IntervalCases

namespace Erdos151.Order67.RankTwelveSupport
set_option maxRecDepth 90000
set_option maxHeartbeats 0

private def nine_1874_record : NineConeRecord := ⟨#[320,320,384,384,384,384,131,124,63],[(31,10), (47,10), (55,10), (59,10), (61,13), (62,13), (63,10), (124,13)]⟩

private def nine_1875_record : NineConeRecord := ⟨#[320,320,384,384,448,448,51,60,63],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10)]⟩

private def nine_1876_record : NineConeRecord := ⟨#[320,384,384,448,448,448,57,62,63],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,13), (63,10)]⟩

private def nine_1877_record : NineConeRecord := ⟨#[320,384,448,448,448,448,61,62,63],[(31,10), (47,10), (55,10), (59,10), (61,13), (62,13), (63,10)]⟩

private def nine_1878_record : NineConeRecord := ⟨#[384,28,98,386,386,388,388,121,121],[(121,10)]⟩

private def nine_1879_record : NineConeRecord := ⟨#[384,44,82,146,268,386,388,105,113],[]⟩

private def nine_1880_record : NineConeRecord := ⟨#[384,56,88,134,262,386,388,105,113],[(121,10)]⟩

private def nine_1881_record : NineConeRecord := ⟨#[384,76,146,290,292,152,386,101,89],[]⟩

private def nine_1882_record : NineConeRecord := ⟨#[384,104,112,386,388,390,390,121,121],[(121,10)]⟩

private def nine_1883_record : NineConeRecord := ⟨#[384,112,392,116,394,394,394,117,117],[(117,10)]⟩

private def nine_1884_record : NineConeRecord := ⟨#[384,120,120,390,390,390,390,121,121],[(121,10)]⟩

private def nine_1885_record : NineConeRecord := ⟨#[384,140,274,290,196,200,304,51,77],[]⟩

private def nine_1886_record : NineConeRecord := ⟨#[384,384,112,112,396,396,396,115,115],[(115,13)]⟩

private def nine_1887_record : NineConeRecord := ⟨#[384,384,112,176,268,268,388,75,115],[(115,10)]⟩

private def nine_1888_record : NineConeRecord := ⟨#[384,384,384,112,392,392,392,119,119],[(55,10), (87,10), (103,10), (115,10), (117,10), (118,10), (119,10)]⟩

private def nine_1889_record : NineConeRecord := ⟨#[384,384,384,176,328,328,176,79,55],[(55,10), (79,10)]⟩

private def nine_1890_record : NineConeRecord := ⟨#[384,384,384,384,384,384,384,127,127],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10), (79,10), (87,10), (91,10), (93,10), (94,10), (95,10), (103,10), (107,10), (109,10), (110,10), (111,10), (115,10), (117,10), (118,10), (119,10), (121,10), (122,10), (123,10), (124,10), (125,10), (126,10), (127,10)]⟩

private def nine_1891_record : NineConeRecord := ⟨#[384,384,448,448,448,448,60,63,63],[(31,10), (47,10), (55,10), (59,10), (61,10), (62,10), (63,10)]⟩
private theorem nine_1874_valid : (nine_1874_record.rows == nineExpectedRows 1874 && nineRecordCovers nine_1874_record && nineRecordReplays nine_1874_record) = true := by decide +kernel
private theorem nine_1875_valid : (nine_1875_record.rows == nineExpectedRows 1875 && nineRecordCovers nine_1875_record && nineRecordReplays nine_1875_record) = true := by decide +kernel
private theorem nine_1876_valid : (nine_1876_record.rows == nineExpectedRows 1876 && nineRecordCovers nine_1876_record && nineRecordReplays nine_1876_record) = true := by decide +kernel
private theorem nine_1877_valid : (nine_1877_record.rows == nineExpectedRows 1877 && nineRecordCovers nine_1877_record && nineRecordReplays nine_1877_record) = true := by decide +kernel
private theorem nine_1878_valid : (nine_1878_record.rows == nineExpectedRows 1878 && nineRecordCovers nine_1878_record && nineRecordReplays nine_1878_record) = true := by decide +kernel
private theorem nine_1879_valid : (nine_1879_record.rows == nineExpectedRows 1879 && nineRecordCovers nine_1879_record && nineRecordReplays nine_1879_record) = true := by decide +kernel
private theorem nine_1880_valid : (nine_1880_record.rows == nineExpectedRows 1880 && nineRecordCovers nine_1880_record && nineRecordReplays nine_1880_record) = true := by decide +kernel
private theorem nine_1881_valid : (nine_1881_record.rows == nineExpectedRows 1881 && nineRecordCovers nine_1881_record && nineRecordReplays nine_1881_record) = true := by decide +kernel
private theorem nine_1882_valid : (nine_1882_record.rows == nineExpectedRows 1882 && nineRecordCovers nine_1882_record && nineRecordReplays nine_1882_record) = true := by decide +kernel
private theorem nine_1883_valid : (nine_1883_record.rows == nineExpectedRows 1883 && nineRecordCovers nine_1883_record && nineRecordReplays nine_1883_record) = true := by decide +kernel
private theorem nine_1884_valid : (nine_1884_record.rows == nineExpectedRows 1884 && nineRecordCovers nine_1884_record && nineRecordReplays nine_1884_record) = true := by decide +kernel
private theorem nine_1885_valid : (nine_1885_record.rows == nineExpectedRows 1885 && nineRecordCovers nine_1885_record && nineRecordReplays nine_1885_record) = true := by decide +kernel
private theorem nine_1886_valid : (nine_1886_record.rows == nineExpectedRows 1886 && nineRecordCovers nine_1886_record && nineRecordReplays nine_1886_record) = true := by decide +kernel
private theorem nine_1887_valid : (nine_1887_record.rows == nineExpectedRows 1887 && nineRecordCovers nine_1887_record && nineRecordReplays nine_1887_record) = true := by decide +kernel
private theorem nine_1888_valid : (nine_1888_record.rows == nineExpectedRows 1888 && nineRecordCovers nine_1888_record && nineRecordReplays nine_1888_record) = true := by decide +kernel
private theorem nine_1889_valid : (nine_1889_record.rows == nineExpectedRows 1889 && nineRecordCovers nine_1889_record && nineRecordReplays nine_1889_record) = true := by decide +kernel
private theorem nine_1890_valid : (nine_1890_record.rows == nineExpectedRows 1890 && nineRecordCovers nine_1890_record && nineRecordReplays nine_1890_record) = true := by decide +kernel
private theorem nine_1891_valid : (nine_1891_record.rows == nineExpectedRows 1891 && nineRecordCovers nine_1891_record && nineRecordReplays nine_1891_record) = true := by decide +kernel

private def nine_block_1874_items : Array NineConeRecord := #[nine_1874_record, nine_1875_record, nine_1876_record, nine_1877_record, nine_1878_record, nine_1879_record, nine_1880_record, nine_1881_record, nine_1882_record, nine_1883_record, nine_1884_record, nine_1885_record, nine_1886_record, nine_1887_record, nine_1888_record, nine_1889_record, nine_1890_record, nine_1891_record]
theorem nine_block_1874_1892_covered : NineCovered 1874 1892 := by
  apply nine_covered_of_block 1874 1892 nine_block_1874_items (by decide)
  apply List.all_eq_true.mpr
  intro j hj
  have hBound : j < 18 := List.mem_range.mp hj
  interval_cases j
  · exact nine_1874_valid
  · exact nine_1875_valid
  · exact nine_1876_valid
  · exact nine_1877_valid
  · exact nine_1878_valid
  · exact nine_1879_valid
  · exact nine_1880_valid
  · exact nine_1881_valid
  · exact nine_1882_valid
  · exact nine_1883_valid
  · exact nine_1884_valid
  · exact nine_1885_valid
  · exact nine_1886_valid
  · exact nine_1887_valid
  · exact nine_1888_valid
  · exact nine_1889_valid
  · exact nine_1890_valid
  · exact nine_1891_valid

#print axioms nine_block_1874_1892_covered
end Erdos151.Order67.RankTwelveSupport
