import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_56 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7168+k) && rowsCover graph43 (7168+k)) = true := by decide +kernel
theorem graph43_block_57 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7296+k) && rowsCover graph43 (7296+k)) = true := by decide +kernel
theorem graph43_block_58 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7424+k) && rowsCover graph43 (7424+k)) = true := by decide +kernel
theorem graph43_block_59 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7552+k) && rowsCover graph43 (7552+k)) = true := by decide +kernel
theorem graph43_block_60 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7680+k) && rowsCover graph43 (7680+k)) = true := by decide +kernel
theorem graph43_block_61 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7808+k) && rowsCover graph43 (7808+k)) = true := by decide +kernel
theorem graph43_block_62 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7936+k) && rowsCover graph43 (7936+k)) = true := by decide +kernel
theorem graph43_block_63 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (8064+k) && rowsCover graph43 (8064+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
