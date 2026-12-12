import Order67ThirteenHighElevenLowWord43

namespace Erdos151.Order67.RankElevenLowWord
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem graph43_block_32 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4096+k) && rowsCover graph43 (4096+k)) = true := by decide +kernel
theorem graph43_block_33 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4224+k) && rowsCover graph43 (4224+k)) = true := by decide +kernel
theorem graph43_block_34 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4352+k) && rowsCover graph43 (4352+k)) = true := by decide +kernel
theorem graph43_block_35 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4480+k) && rowsCover graph43 (4480+k)) = true := by decide +kernel
theorem graph43_block_36 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4608+k) && rowsCover graph43 (4608+k)) = true := by decide +kernel
theorem graph43_block_37 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4736+k) && rowsCover graph43 (4736+k)) = true := by decide +kernel
theorem graph43_block_38 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4864+k) && rowsCover graph43 (4864+k)) = true := by decide +kernel
theorem graph43_block_39 : (List.range 128).all (fun k =>
    lowMaskOK graph43 (4992+k) && rowsCover graph43 (4992+k)) = true := by decide +kernel

end Erdos151.Order67.RankElevenLowWord
