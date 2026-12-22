import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h6656 : DiscardInterval discardProfile118 discardTable118 6656 6688 :=
  discard_interval_of_check _ _ 6656 32 (by decide +kernel)
private theorem h6688 : DiscardInterval discardProfile118 discardTable118 6688 6720 :=
  discard_interval_of_check _ _ 6688 32 (by decide +kernel)
private theorem h6720 : DiscardInterval discardProfile118 discardTable118 6720 6752 :=
  discard_interval_of_check _ _ 6720 32 (by decide +kernel)
private theorem h6752 : DiscardInterval discardProfile118 discardTable118 6752 6784 :=
  discard_interval_of_check _ _ 6752 32 (by decide +kernel)
private theorem h6784 : DiscardInterval discardProfile118 discardTable118 6784 6816 :=
  discard_interval_of_check _ _ 6784 32 (by decide +kernel)
private theorem h6816 : DiscardInterval discardProfile118 discardTable118 6816 6848 :=
  discard_interval_of_check _ _ 6816 32 (by decide +kernel)
private theorem h6848 : DiscardInterval discardProfile118 discardTable118 6848 6880 :=
  discard_interval_of_check _ _ 6848 32 (by decide +kernel)
private theorem h6880 : DiscardInterval discardProfile118 discardTable118 6880 6912 :=
  discard_interval_of_check _ _ 6880 32 (by decide +kernel)
theorem discard_118_from_6656 : DiscardInterval discardProfile118 discardTable118 6656 6912 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h6656 h6688) (discard_interval_join h6720 h6752)) (discard_interval_join (discard_interval_join h6784 h6816) (discard_interval_join h6848 h6880)))
#print axioms discard_118_from_6656
end Erdos151.Order67.RankTwelveProfile
