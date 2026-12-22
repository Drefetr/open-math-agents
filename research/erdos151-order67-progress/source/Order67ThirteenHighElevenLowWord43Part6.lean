import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_48 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6144+k) && rowsCover graph43 (6144+k)) = true := by decide +kernel
theorem graph43_block_49 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6272+k) && rowsCover graph43 (6272+k)) = true := by decide +kernel
theorem graph43_block_50 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6400+k) && rowsCover graph43 (6400+k)) = true := by decide +kernel
theorem graph43_block_51 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6528+k) && rowsCover graph43 (6528+k)) = true := by decide +kernel
theorem graph43_block_52 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6656+k) && rowsCover graph43 (6656+k)) = true := by decide +kernel
theorem graph43_block_53 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6784+k) && rowsCover graph43 (6784+k)) = true := by decide +kernel
theorem graph43_block_54 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (6912+k) && rowsCover graph43 (6912+k)) = true := by decide +kernel
theorem graph43_block_55 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (7040+k) && rowsCover graph43 (7040+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
