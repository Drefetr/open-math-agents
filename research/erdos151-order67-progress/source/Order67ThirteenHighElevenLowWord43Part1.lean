import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_8 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1024+k) && rowsCover graph43 (1024+k)) = true := by decide +kernel
theorem graph43_block_9 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1152+k) && rowsCover graph43 (1152+k)) = true := by decide +kernel
theorem graph43_block_10 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1280+k) && rowsCover graph43 (1280+k)) = true := by decide +kernel
theorem graph43_block_11 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1408+k) && rowsCover graph43 (1408+k)) = true := by decide +kernel
theorem graph43_block_12 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1536+k) && rowsCover graph43 (1536+k)) = true := by decide +kernel
theorem graph43_block_13 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1664+k) && rowsCover graph43 (1664+k)) = true := by decide +kernel
theorem graph43_block_14 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1792+k) && rowsCover graph43 (1792+k)) = true := by decide +kernel
theorem graph43_block_15 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (1920+k) && rowsCover graph43 (1920+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
