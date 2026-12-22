import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h256 : DiscardInterval discardProfile122 discardTable122 256 288 :=
  discard_interval_of_check _ _ 256 32 (by decide +kernel)
private theorem h288 : DiscardInterval discardProfile122 discardTable122 288 320 :=
  discard_interval_of_check _ _ 288 32 (by decide +kernel)
private theorem h320 : DiscardInterval discardProfile122 discardTable122 320 352 :=
  discard_interval_of_check _ _ 320 32 (by decide +kernel)
private theorem h352 : DiscardInterval discardProfile122 discardTable122 352 384 :=
  discard_interval_of_check _ _ 352 32 (by decide +kernel)
private theorem h384 : DiscardInterval discardProfile122 discardTable122 384 416 :=
  discard_interval_of_check _ _ 384 32 (by decide +kernel)
private theorem h416 : DiscardInterval discardProfile122 discardTable122 416 448 :=
  discard_interval_of_check _ _ 416 32 (by decide +kernel)
private theorem h448 : DiscardInterval discardProfile122 discardTable122 448 480 :=
  discard_interval_of_check _ _ 448 32 (by decide +kernel)
private theorem h480 : DiscardInterval discardProfile122 discardTable122 480 512 :=
  discard_interval_of_check _ _ 480 32 (by decide +kernel)
theorem discard_122_from_256 : DiscardInterval discardProfile122 discardTable122 256 512 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h256 h288) (discard_interval_join h320 h352)) (discard_interval_join (discard_interval_join h384 h416) (discard_interval_join h448 h480)))
#print axioms discard_122_from_256
end Erdos151.Order67.RankTwelveProfile
