import Order67ResidualRootTripleWidths
import Order67ResidualRootPackedWidthOptions
import Order67ResidualSixteenS215N56CachedCheck12Bucket28362195e2bd860a
import Order67ResidualSixteenS215N56CachedCheck12Bucket3a4b250202bdf8b8
import Order67ResidualSixteenS215N56CachedCheck12Bucketc0ab12d9132fa22a
import Order67ResidualSixteenS215N56CachedCheck12Bucket383716548c667a3e
import Order67ResidualSixteenS215N56CachedCheck12Bucket7a8ac221cf1e2156
import Order67ResidualSixteenS215N56CachedCheck12Bucket742a86cba26bff2c
import Order67ResidualSixteenS215N56CachedCheck12Bucket5ccbff578f3b6065
import Order67ResidualSixteenS215N56CachedCheck12Bucket68b16f1875d6d6e7

/-! Kernel checks for a finite first-row mask partition. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS215N56CachedCheck12 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 6277101735386703152033556252591221224735761190757565006655 106142899176731184270239891312522777064822428070624114213270585184786636079104 residualRootWidthOptions215 [([4, 3, 3, 4, 4, 4, 4], [0, 3, 4, 5, 6, 1, 2], [])] = true := by
  apply residual_root_triple_width_witness_checked_by_buckets (buckets := [[23, 27, 29, 39, 43], [45, 54, 58, 60, 71], [77, 86, 99, 101, 102], [105, 108, 114, 116, 139], [141, 147, 149, 153, 154], [156, 170, 178, 184, 195], [197, 201, 204, 210, 212], [226, 232, 240]])
  · decide
  · decide +kernel
  · intro bucket hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket28362195e2bd860a
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket3a4b250202bdf8b8
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucketc0ab12d9132fa22a
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket383716548c667a3e
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket7a8ac221cf1e2156
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket742a86cba26bff2c
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket5ccbff578f3b6065
    · exact Order67ResidualSixteenS215N56CachedCheck12Bucket68b16f1875d6d6e7

end Erdos151.Order67
