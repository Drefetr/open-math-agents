import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_40 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5120+k) && rowsCover graph43 (5120+k)) = true := by decide +kernel
theorem graph43_block_41 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5248+k) && rowsCover graph43 (5248+k)) = true := by decide +kernel
theorem graph43_block_42 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5376+k) && rowsCover graph43 (5376+k)) = true := by decide +kernel
theorem graph43_block_43 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5504+k) && rowsCover graph43 (5504+k)) = true := by decide +kernel
theorem graph43_block_44 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5632+k) && rowsCover graph43 (5632+k)) = true := by decide +kernel
theorem graph43_block_45 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5760+k) && rowsCover graph43 (5760+k)) = true := by decide +kernel
theorem graph43_block_46 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (5888+k) && rowsCover graph43 (5888+k)) = true := by decide +kernel
theorem graph43_block_47 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6016+k) && rowsCover graph43 (6016+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
