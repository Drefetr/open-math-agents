import Order67ThirteenHighTwelvePackedBlockAppend
import Order67ThirteenHighTwelvePacked4Core1Part00
import Order67ThirteenHighTwelvePacked4Core1Part01
import Order67ThirteenHighTwelvePacked4Core1Part02
import Order67ThirteenHighTwelvePacked4Core1Part03
import Order67ThirteenHighTwelvePacked4Core1Part04
import Order67ThirteenHighTwelvePacked4Core1Part05
import Order67ThirteenHighTwelvePacked4Core1Part06
import Order67ThirteenHighTwelvePacked4Core1Part07
import Order67ThirteenHighTwelvePacked4Core1Part08

/-! Combine the independently checked trace blocks for this omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
def packed_4_1_blocks : List (List (Nat × Nat)) :=
  (packed_4_1_part0_blocks ++
  (packed_4_1_part1_blocks ++
  (packed_4_1_part2_blocks ++
  (packed_4_1_part3_blocks ++
  (packed_4_1_part4_blocks ++
  (packed_4_1_part5_blocks ++
  (packed_4_1_part6_blocks ++
  (packed_4_1_part7_blocks ++
  packed_4_1_part8_blocks))))))))

theorem packed_4_1_checked (s p : Nat) (hm : (s,p) ∈ packed_4_1_blocks.flatten) :
    packedCutCheck 4 139264 s p = true := by
  exact (packed_blocks_append packed_4_1_part0_blocks _ packed_4_1_part0_checked
    (packed_blocks_append packed_4_1_part1_blocks _ packed_4_1_part1_checked
    (packed_blocks_append packed_4_1_part2_blocks _ packed_4_1_part2_checked
    (packed_blocks_append packed_4_1_part3_blocks _ packed_4_1_part3_checked
    (packed_blocks_append packed_4_1_part4_blocks _ packed_4_1_part4_checked
    (packed_blocks_append packed_4_1_part5_blocks _ packed_4_1_part5_checked
    (packed_blocks_append packed_4_1_part6_blocks _ packed_4_1_part6_checked
    (packed_blocks_append packed_4_1_part7_blocks _ packed_4_1_part7_checked
    packed_4_1_part8_checked)))))))) s p hm

#print axioms packed_4_1_checked
end Erdos151.Order67.RankTwelveSupport
