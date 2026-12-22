import Order67ResidualRootPackedWidthOptions
import Order67ResidualRootTripleWidths

/-! Batched kernel checks. -/
namespace Erdos151.Order67
set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS243N56CachedCheck0 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 [([5, 0, 3, 3, 3, 0, 0], [0, 2, 3, 4], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS243N56CachedCheck1 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 [([4, 0, 4, 3, 3, 0, 0], [0, 2, 3, 4], [])] = true := by
  decide +kernel

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem Order67ResidualSixteenS243N56CachedCheck2 :
    residualRootTripleWidthWitnessCheckWithOptions 8 7 #[6, 25, 97, 98, 98, 28, 28] 1461524025528669747587240850275508379479124939039 108047409337361090734318084105256749856096934184878864583656989250711980081152 residualRootWidthOptions243 [([4, 3, 3, 3, 3, 3, 0], [0, 1, 2, 3, 4, 5], [])] = true := by
  decide +kernel

end Erdos151.Order67
