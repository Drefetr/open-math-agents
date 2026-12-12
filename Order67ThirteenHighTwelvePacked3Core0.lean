import Order67ThirteenHighTwelvePackedBlockAppend
import Order67ThirteenHighTwelvePacked3Core0Part00
import Order67ThirteenHighTwelvePacked3Core0Part01
import Order67ThirteenHighTwelvePacked3Core0Part02
import Order67ThirteenHighTwelvePacked3Core0Part03
import Order67ThirteenHighTwelvePacked3Core0Part04
import Order67ThirteenHighTwelvePacked3Core0Part05
import Order67ThirteenHighTwelvePacked3Core0Part06
import Order67ThirteenHighTwelvePacked3Core0Part07
import Order67ThirteenHighTwelvePacked3Core0Part08

/-! Combine the independently checked trace blocks for this omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
def packed_3_0_blocks : List (List (Nat × Nat)) :=
  (packed_3_0_part0_blocks ++
  (packed_3_0_part1_blocks ++
  (packed_3_0_part2_blocks ++
  (packed_3_0_part3_blocks ++
  (packed_3_0_part4_blocks ++
  (packed_3_0_part5_blocks ++
  (packed_3_0_part6_blocks ++
  (packed_3_0_part7_blocks ++
  packed_3_0_part8_blocks))))))))

theorem packed_3_0_checked (s p : Nat) (hm : (s,p) ∈ packed_3_0_blocks.flatten) :
    packedCutCheck 3 0 s p = true := by
  exact (packed_blocks_append packed_3_0_part0_blocks _ packed_3_0_part0_checked
    (packed_blocks_append packed_3_0_part1_blocks _ packed_3_0_part1_checked
    (packed_blocks_append packed_3_0_part2_blocks _ packed_3_0_part2_checked
    (packed_blocks_append packed_3_0_part3_blocks _ packed_3_0_part3_checked
    (packed_blocks_append packed_3_0_part4_blocks _ packed_3_0_part4_checked
    (packed_blocks_append packed_3_0_part5_blocks _ packed_3_0_part5_checked
    (packed_blocks_append packed_3_0_part6_blocks _ packed_3_0_part6_checked
    (packed_blocks_append packed_3_0_part7_blocks _ packed_3_0_part7_checked
    packed_3_0_part8_checked)))))))) s p hm

#print axioms packed_3_0_checked
end Erdos151.Order67.RankTwelveSupport
