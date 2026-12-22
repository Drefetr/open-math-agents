import Order67ThirteenHighElevenRootedNineSevenChunk1Second1Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second2Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second3Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second4Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second5Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second6Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second8Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second9Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second10Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second12Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second16Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second17Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second18Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second20Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second24Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second32Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second33Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second34Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second36Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second40Luna
import Order67ThirteenHighElevenRootedNineSevenChunk1Second48Luna

namespace Erdos151.Order67

/- The 21 second-mask fibers are all present, including every empty fiber. -/
theorem rooted_chunk1_second_partition_luna :
    (List.map (fun s => (rootedSecondChunkInsertion 1 s).length)
      (rootedAllowedMasks.filter (fun s => decide (1 ≤ s))) ) =
      [0, 2, 2, 3, 3, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by
  simp [rootedAllowedMasks, rooted_chunk1_second_1_length_luna,
    rooted_chunk1_second_2_length_luna, rooted_chunk1_second_3_length_luna,
    rooted_chunk1_second_4_length_luna, rooted_chunk1_second_5_length_luna,
    rooted_chunk1_second_6_length_luna, rooted_chunk1_second_8_length_luna,
    rooted_chunk1_second_9_length_luna, rooted_chunk1_second_10_length_luna,
    rooted_chunk1_second_12_length_luna, rooted_chunk1_second_16_length_luna,
    rooted_chunk1_second_17_length_luna, rooted_chunk1_second_18_length_luna,
    rooted_chunk1_second_20_length_luna, rooted_chunk1_second_24_length_luna,
    rooted_chunk1_second_32_length_luna, rooted_chunk1_second_33_length_luna,
    rooted_chunk1_second_34_length_luna, rooted_chunk1_second_36_length_luna,
    rooted_chunk1_second_40_length_luna, rooted_chunk1_second_48_length_luna]

theorem rooted_chunk1_second_sum_luna :
    ((rootedAllowedMasks.filter (fun s => decide (1 ≤ s))).map
      (fun s => (rootedSecondChunkInsertion 1 s).length)).sum = 17 := by
  rw [rooted_chunk1_second_partition_luna]
  decide

theorem rooted_chunk1_insertion_length_luna :
    (rootedFirstChunkInsertion 1).length = 17 := by
  rw [rootedFirstChunkInsertion, List.length_flatMap]
  simpa only [List.map_map, Function.comp_def] using rooted_chunk1_second_sum_luna

theorem rooted_chunk1_length_luna : (rootedFirstChunk 1).length = 17 := by
  rw [← rootedFirstChunkInsertion_eq]
  exact rooted_chunk1_insertion_length_luna

#print axioms rooted_chunk1_second_partition_luna
#print axioms rooted_chunk1_second_sum_luna
#print axioms rooted_chunk1_insertion_length_luna
#print axioms rooted_chunk1_length_luna

end Erdos151.Order67
