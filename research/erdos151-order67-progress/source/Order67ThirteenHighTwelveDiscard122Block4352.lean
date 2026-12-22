import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h4352 : DiscardInterval discardProfile122 discardTable122 4352 4384 :=
  discard_interval_of_check _ _ 4352 32 (by decide +kernel)
private theorem h4384 : DiscardInterval discardProfile122 discardTable122 4384 4416 :=
  discard_interval_of_check _ _ 4384 32 (by decide +kernel)
private theorem h4416 : DiscardInterval discardProfile122 discardTable122 4416 4448 :=
  discard_interval_of_check _ _ 4416 32 (by decide +kernel)
private theorem h4448 : DiscardInterval discardProfile122 discardTable122 4448 4480 :=
  discard_interval_of_check _ _ 4448 32 (by decide +kernel)
private theorem h4480 : DiscardInterval discardProfile122 discardTable122 4480 4512 :=
  discard_interval_of_check _ _ 4480 32 (by decide +kernel)
private theorem h4512 : DiscardInterval discardProfile122 discardTable122 4512 4544 :=
  discard_interval_of_check _ _ 4512 32 (by decide +kernel)
private theorem h4544 : DiscardInterval discardProfile122 discardTable122 4544 4576 :=
  discard_interval_of_check _ _ 4544 32 (by decide +kernel)
private theorem h4576 : DiscardInterval discardProfile122 discardTable122 4576 4608 :=
  discard_interval_of_check _ _ 4576 32 (by decide +kernel)
theorem discard_122_from_4352 : DiscardInterval discardProfile122 discardTable122 4352 4608 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h4352 h4384) (discard_interval_join h4416 h4448)) (discard_interval_join (discard_interval_join h4480 h4512) (discard_interval_join h4544 h4576)))
#print axioms discard_122_from_4352
end Erdos151.Order67.RankTwelveProfile
