import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h7424 : DiscardInterval discardProfile118 discardTable118 7424 7456 :=
  discard_interval_of_check _ _ 7424 32 (by decide +kernel)
private theorem h7456 : DiscardInterval discardProfile118 discardTable118 7456 7488 :=
  discard_interval_of_check _ _ 7456 32 (by decide +kernel)
private theorem h7488 : DiscardInterval discardProfile118 discardTable118 7488 7520 :=
  discard_interval_of_check _ _ 7488 32 (by decide +kernel)
private theorem h7520 : DiscardInterval discardProfile118 discardTable118 7520 7552 :=
  discard_interval_of_check _ _ 7520 32 (by decide +kernel)
private theorem h7552 : DiscardInterval discardProfile118 discardTable118 7552 7584 :=
  discard_interval_of_check _ _ 7552 32 (by decide +kernel)
private theorem h7584 : DiscardInterval discardProfile118 discardTable118 7584 7616 :=
  discard_interval_of_check _ _ 7584 32 (by decide +kernel)
private theorem h7616 : DiscardInterval discardProfile118 discardTable118 7616 7648 :=
  discard_interval_of_check _ _ 7616 32 (by decide +kernel)
private theorem h7648 : DiscardInterval discardProfile118 discardTable118 7648 7680 :=
  discard_interval_of_check _ _ 7648 32 (by decide +kernel)
theorem discard_118_from_7424 : DiscardInterval discardProfile118 discardTable118 7424 7680 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h7424 h7456) (discard_interval_join h7488 h7520)) (discard_interval_join (discard_interval_join h7552 h7584) (discard_interval_join h7616 h7648)))
#print axioms discard_118_from_7424
end Erdos151.Order67.RankTwelveProfile
