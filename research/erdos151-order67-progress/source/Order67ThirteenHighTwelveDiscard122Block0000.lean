import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h0 : DiscardInterval discardProfile122 discardTable122 0 32 :=
  discard_interval_of_check _ _ 0 32 (by decide +kernel)
private theorem h32 : DiscardInterval discardProfile122 discardTable122 32 64 :=
  discard_interval_of_check _ _ 32 32 (by decide +kernel)
private theorem h64 : DiscardInterval discardProfile122 discardTable122 64 96 :=
  discard_interval_of_check _ _ 64 32 (by decide +kernel)
private theorem h96 : DiscardInterval discardProfile122 discardTable122 96 128 :=
  discard_interval_of_check _ _ 96 32 (by decide +kernel)
private theorem h128 : DiscardInterval discardProfile122 discardTable122 128 160 :=
  discard_interval_of_check _ _ 128 32 (by decide +kernel)
private theorem h160 : DiscardInterval discardProfile122 discardTable122 160 192 :=
  discard_interval_of_check _ _ 160 32 (by decide +kernel)
private theorem h192 : DiscardInterval discardProfile122 discardTable122 192 224 :=
  discard_interval_of_check _ _ 192 32 (by decide +kernel)
private theorem h224 : DiscardInterval discardProfile122 discardTable122 224 256 :=
  discard_interval_of_check _ _ 224 32 (by decide +kernel)
theorem discard_122_from_0 : DiscardInterval discardProfile122 discardTable122 0 256 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h0 h32) (discard_interval_join h64 h96)) (discard_interval_join (discard_interval_join h128 h160) (discard_interval_join h192 h224)))
#print axioms discard_122_from_0
end Erdos151.Order67.RankTwelveProfile
