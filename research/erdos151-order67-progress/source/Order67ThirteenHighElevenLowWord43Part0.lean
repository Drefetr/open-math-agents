import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_0 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (0+k) && rowsCover graph43 (0+k)) = true := by decide +kernel
theorem graph43_block_1 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (128+k) && rowsCover graph43 (128+k)) = true := by decide +kernel
theorem graph43_block_2 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (256+k) && rowsCover graph43 (256+k)) = true := by decide +kernel
theorem graph43_block_3 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (384+k) && rowsCover graph43 (384+k)) = true := by decide +kernel
theorem graph43_block_4 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (512+k) && rowsCover graph43 (512+k)) = true := by decide +kernel
theorem graph43_block_5 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (640+k) && rowsCover graph43 (640+k)) = true := by decide +kernel
theorem graph43_block_6 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (768+k) && rowsCover graph43 (768+k)) = true := by decide +kernel
theorem graph43_block_7 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (896+k) && rowsCover graph43 (896+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
