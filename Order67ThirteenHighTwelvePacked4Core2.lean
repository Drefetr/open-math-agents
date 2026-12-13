import Order67ThirteenHighTwelvePackedBlockAppend
import Order67ThirteenHighTwelvePacked4Core2Part00
import Order67ThirteenHighTwelvePacked4Core2Part01
import Order67ThirteenHighTwelvePacked4Core2Part02
import Order67ThirteenHighTwelvePacked4Core2Part03
import Order67ThirteenHighTwelvePacked4Core2Part04
import Order67ThirteenHighTwelvePacked4Core2Part05
import Order67ThirteenHighTwelvePacked4Core2Part06
import Order67ThirteenHighTwelvePacked4Core2Part07

/-! Combine the independently checked trace blocks for this omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
def packed_4_2_blocks : List (List (Nat × Nat)) :=
  (packed_4_2_part0_blocks ++
  (packed_4_2_part1_blocks ++
  (packed_4_2_part2_blocks ++
  (packed_4_2_part3_blocks ++
  (packed_4_2_part4_blocks ++
  (packed_4_2_part5_blocks ++
  (packed_4_2_part6_blocks ++
  packed_4_2_part7_blocks)))))))

theorem packed_4_2_checked (s p : Nat) (hm : (s,p) ∈ packed_4_2_blocks.flatten) :
    packedCutCheck 4 205056 s p = true := by
  exact (packed_blocks_append packed_4_2_part0_blocks _ packed_4_2_part0_checked
    (packed_blocks_append packed_4_2_part1_blocks _ packed_4_2_part1_checked
    (packed_blocks_append packed_4_2_part2_blocks _ packed_4_2_part2_checked
    (packed_blocks_append packed_4_2_part3_blocks _ packed_4_2_part3_checked
    (packed_blocks_append packed_4_2_part4_blocks _ packed_4_2_part4_checked
    (packed_blocks_append packed_4_2_part5_blocks _ packed_4_2_part5_checked
    (packed_blocks_append packed_4_2_part6_blocks _ packed_4_2_part6_checked
    packed_4_2_part7_checked))))))) s p hm

#print axioms packed_4_2_checked
end Erdos151.Order67.RankTwelveSupport
