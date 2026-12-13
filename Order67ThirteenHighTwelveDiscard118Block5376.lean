import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h5376 : DiscardInterval discardProfile118 discardTable118 5376 5408 :=
  discard_interval_of_check _ _ 5376 32 (by decide +kernel)
private theorem h5408 : DiscardInterval discardProfile118 discardTable118 5408 5440 :=
  discard_interval_of_check _ _ 5408 32 (by decide +kernel)
private theorem h5440 : DiscardInterval discardProfile118 discardTable118 5440 5472 :=
  discard_interval_of_check _ _ 5440 32 (by decide +kernel)
private theorem h5472 : DiscardInterval discardProfile118 discardTable118 5472 5504 :=
  discard_interval_of_check _ _ 5472 32 (by decide +kernel)
private theorem h5504 : DiscardInterval discardProfile118 discardTable118 5504 5536 :=
  discard_interval_of_check _ _ 5504 32 (by decide +kernel)
private theorem h5536 : DiscardInterval discardProfile118 discardTable118 5536 5568 :=
  discard_interval_of_check _ _ 5536 32 (by decide +kernel)
private theorem h5568 : DiscardInterval discardProfile118 discardTable118 5568 5600 :=
  discard_interval_of_check _ _ 5568 32 (by decide +kernel)
private theorem h5600 : DiscardInterval discardProfile118 discardTable118 5600 5632 :=
  discard_interval_of_check _ _ 5600 32 (by decide +kernel)
theorem discard_118_from_5376 : DiscardInterval discardProfile118 discardTable118 5376 5632 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h5376 h5408) (discard_interval_join h5440 h5472)) (discard_interval_join (discard_interval_join h5504 h5536) (discard_interval_join h5568 h5600)))
#print axioms discard_118_from_5376
end Erdos151.Order67.RankTwelveProfile
