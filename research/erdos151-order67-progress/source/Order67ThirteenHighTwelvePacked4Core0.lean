import Order67ThirteenHighTwelvePackedBlockAppend
import Order67ThirteenHighTwelvePacked4Core0Part00
import Order67ThirteenHighTwelvePacked4Core0Part01
import Order67ThirteenHighTwelvePacked4Core0Part02
import Order67ThirteenHighTwelvePacked4Core0Part03
import Order67ThirteenHighTwelvePacked4Core0Part04
import Order67ThirteenHighTwelvePacked4Core0Part05
import Order67ThirteenHighTwelvePacked4Core0Part06
import Order67ThirteenHighTwelvePacked4Core0Part07
import Order67ThirteenHighTwelvePacked4Core0Part08
import Order67ThirteenHighTwelvePacked4Core0Part09
import Order67ThirteenHighTwelvePacked4Core0Part10

/-! Combine the independently checked trace blocks for this omitted core. -/
namespace Erdos151.Order67.RankTwelveSupport
def packed_4_0_blocks : List (List (Nat × Nat)) :=
  (packed_4_0_part0_blocks ++
  (packed_4_0_part1_blocks ++
  (packed_4_0_part2_blocks ++
  (packed_4_0_part3_blocks ++
  (packed_4_0_part4_blocks ++
  (packed_4_0_part5_blocks ++
  (packed_4_0_part6_blocks ++
  (packed_4_0_part7_blocks ++
  (packed_4_0_part8_blocks ++
  (packed_4_0_part9_blocks ++
  packed_4_0_part10_blocks))))))))))

theorem packed_4_0_checked (s p : Nat) (hm : (s,p) ∈ packed_4_0_blocks.flatten) :
    packedCutCheck 4 0 s p = true := by
  exact (packed_blocks_append packed_4_0_part0_blocks _ packed_4_0_part0_checked
    (packed_blocks_append packed_4_0_part1_blocks _ packed_4_0_part1_checked
    (packed_blocks_append packed_4_0_part2_blocks _ packed_4_0_part2_checked
    (packed_blocks_append packed_4_0_part3_blocks _ packed_4_0_part3_checked
    (packed_blocks_append packed_4_0_part4_blocks _ packed_4_0_part4_checked
    (packed_blocks_append packed_4_0_part5_blocks _ packed_4_0_part5_checked
    (packed_blocks_append packed_4_0_part6_blocks _ packed_4_0_part6_checked
    (packed_blocks_append packed_4_0_part7_blocks _ packed_4_0_part7_checked
    (packed_blocks_append packed_4_0_part8_blocks _ packed_4_0_part8_checked
    (packed_blocks_append packed_4_0_part9_blocks _ packed_4_0_part9_checked
    packed_4_0_part10_checked)))))))))) s p hm

#print axioms packed_4_0_checked
end Erdos151.Order67.RankTwelveSupport
