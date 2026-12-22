import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_16 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2048+k) && rowsCover graph43 (2048+k)) = true := by decide +kernel
theorem graph43_block_17 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2176+k) && rowsCover graph43 (2176+k)) = true := by decide +kernel
theorem graph43_block_18 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2304+k) && rowsCover graph43 (2304+k)) = true := by decide +kernel
theorem graph43_block_19 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2432+k) && rowsCover graph43 (2432+k)) = true := by decide +kernel
theorem graph43_block_20 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2560+k) && rowsCover graph43 (2560+k)) = true := by decide +kernel
theorem graph43_block_21 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2688+k) && rowsCover graph43 (2688+k)) = true := by decide +kernel
theorem graph43_block_22 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2816+k) && rowsCover graph43 (2816+k)) = true := by decide +kernel
theorem graph43_block_23 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (2944+k) && rowsCover graph43 (2944+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
