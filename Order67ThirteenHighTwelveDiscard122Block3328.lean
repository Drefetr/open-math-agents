import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h3328 : DiscardInterval discardProfile122 discardTable122 3328 3360 :=
  discard_interval_of_check _ _ 3328 32 (by decide +kernel)
private theorem h3360 : DiscardInterval discardProfile122 discardTable122 3360 3392 :=
  discard_interval_of_check _ _ 3360 32 (by decide +kernel)
private theorem h3392 : DiscardInterval discardProfile122 discardTable122 3392 3424 :=
  discard_interval_of_check _ _ 3392 32 (by decide +kernel)
private theorem h3424 : DiscardInterval discardProfile122 discardTable122 3424 3456 :=
  discard_interval_of_check _ _ 3424 32 (by decide +kernel)
private theorem h3456 : DiscardInterval discardProfile122 discardTable122 3456 3488 :=
  discard_interval_of_check _ _ 3456 32 (by decide +kernel)
private theorem h3488 : DiscardInterval discardProfile122 discardTable122 3488 3520 :=
  discard_interval_of_check _ _ 3488 32 (by decide +kernel)
private theorem h3520 : DiscardInterval discardProfile122 discardTable122 3520 3552 :=
  discard_interval_of_check _ _ 3520 32 (by decide +kernel)
private theorem h3552 : DiscardInterval discardProfile122 discardTable122 3552 3584 :=
  discard_interval_of_check _ _ 3552 32 (by decide +kernel)
theorem discard_122_from_3328 : DiscardInterval discardProfile122 discardTable122 3328 3584 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h3328 h3360) (discard_interval_join h3392 h3424)) (discard_interval_join (discard_interval_join h3456 h3488) (discard_interval_join h3520 h3552)))
#print axioms discard_122_from_3328
end Erdos151.Order67.RankTwelveProfile
