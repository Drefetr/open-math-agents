import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h1792 : DiscardInterval discardProfile118 discardTable118 1792 1824 :=
  discard_interval_of_check _ _ 1792 32 (by decide +kernel)
private theorem h1824 : DiscardInterval discardProfile118 discardTable118 1824 1856 :=
  discard_interval_of_check _ _ 1824 32 (by decide +kernel)
private theorem h1856 : DiscardInterval discardProfile118 discardTable118 1856 1888 :=
  discard_interval_of_check _ _ 1856 32 (by decide +kernel)
private theorem h1888 : DiscardInterval discardProfile118 discardTable118 1888 1920 :=
  discard_interval_of_check _ _ 1888 32 (by decide +kernel)
private theorem h1920 : DiscardInterval discardProfile118 discardTable118 1920 1952 :=
  discard_interval_of_check _ _ 1920 32 (by decide +kernel)
private theorem h1952 : DiscardInterval discardProfile118 discardTable118 1952 1984 :=
  discard_interval_of_check _ _ 1952 32 (by decide +kernel)
private theorem h1984 : DiscardInterval discardProfile118 discardTable118 1984 2016 :=
  discard_interval_of_check _ _ 1984 32 (by decide +kernel)
private theorem h2016 : DiscardInterval discardProfile118 discardTable118 2016 2048 :=
  discard_interval_of_check _ _ 2016 32 (by decide +kernel)
theorem discard_118_from_1792 : DiscardInterval discardProfile118 discardTable118 1792 2048 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h1792 h1824) (discard_interval_join h1856 h1888)) (discard_interval_join (discard_interval_join h1920 h1952) (discard_interval_join h1984 h2016)))
#print axioms discard_118_from_1792
end Erdos151.Order67.RankTwelveProfile
