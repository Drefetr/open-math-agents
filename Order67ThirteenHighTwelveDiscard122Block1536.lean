import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h1536 : DiscardInterval discardProfile122 discardTable122 1536 1568 :=
  discard_interval_of_check _ _ 1536 32 (by decide +kernel)
private theorem h1568 : DiscardInterval discardProfile122 discardTable122 1568 1600 :=
  discard_interval_of_check _ _ 1568 32 (by decide +kernel)
private theorem h1600 : DiscardInterval discardProfile122 discardTable122 1600 1632 :=
  discard_interval_of_check _ _ 1600 32 (by decide +kernel)
private theorem h1632 : DiscardInterval discardProfile122 discardTable122 1632 1664 :=
  discard_interval_of_check _ _ 1632 32 (by decide +kernel)
private theorem h1664 : DiscardInterval discardProfile122 discardTable122 1664 1696 :=
  discard_interval_of_check _ _ 1664 32 (by decide +kernel)
private theorem h1696 : DiscardInterval discardProfile122 discardTable122 1696 1728 :=
  discard_interval_of_check _ _ 1696 32 (by decide +kernel)
private theorem h1728 : DiscardInterval discardProfile122 discardTable122 1728 1760 :=
  discard_interval_of_check _ _ 1728 32 (by decide +kernel)
private theorem h1760 : DiscardInterval discardProfile122 discardTable122 1760 1792 :=
  discard_interval_of_check _ _ 1760 32 (by decide +kernel)
theorem discard_122_from_1536 : DiscardInterval discardProfile122 discardTable122 1536 1792 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h1536 h1568) (discard_interval_join h1600 h1632)) (discard_interval_join (discard_interval_join h1664 h1696) (discard_interval_join h1728 h1760)))
#print axioms discard_122_from_1536
end Erdos151.Order67.RankTwelveProfile
