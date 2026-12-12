import Order67ThirteenHighElevenLowWord101

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph101_block_13 : (List.range 128).all (fun k => lowMaskOK graph101 (1664+k) && rowsCover graph101 (1664+k)) = true := by decide +kernel
#print axioms graph101_block_13
end Erdos151.Order67.RankElevenLowWord
