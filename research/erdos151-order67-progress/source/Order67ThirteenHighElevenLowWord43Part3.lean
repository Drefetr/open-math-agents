import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_24 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3072+k) && rowsCover graph43 (3072+k)) = true := by decide +kernel
theorem graph43_block_25 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3200+k) && rowsCover graph43 (3200+k)) = true := by decide +kernel
theorem graph43_block_26 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3328+k) && rowsCover graph43 (3328+k)) = true := by decide +kernel
theorem graph43_block_27 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3456+k) && rowsCover graph43 (3456+k)) = true := by decide +kernel
theorem graph43_block_28 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3584+k) && rowsCover graph43 (3584+k)) = true := by decide +kernel
theorem graph43_block_29 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3712+k) && rowsCover graph43 (3712+k)) = true := by decide +kernel
theorem graph43_block_30 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3840+k) && rowsCover graph43 (3840+k)) = true := by decide +kernel
theorem graph43_block_31 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (3968+k) && rowsCover graph43 (3968+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
