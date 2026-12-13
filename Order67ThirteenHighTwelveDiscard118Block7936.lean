import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h7936 : DiscardInterval discardProfile118 discardTable118 7936 7968 :=
  discard_interval_of_check _ _ 7936 32 (by decide +kernel)
private theorem h7968 : DiscardInterval discardProfile118 discardTable118 7968 8000 :=
  discard_interval_of_check _ _ 7968 32 (by decide +kernel)
private theorem h8000 : DiscardInterval discardProfile118 discardTable118 8000 8032 :=
  discard_interval_of_check _ _ 8000 32 (by decide +kernel)
private theorem h8032 : DiscardInterval discardProfile118 discardTable118 8032 8064 :=
  discard_interval_of_check _ _ 8032 32 (by decide +kernel)
private theorem h8064 : DiscardInterval discardProfile118 discardTable118 8064 8096 :=
  discard_interval_of_check _ _ 8064 32 (by decide +kernel)
private theorem h8096 : DiscardInterval discardProfile118 discardTable118 8096 8128 :=
  discard_interval_of_check _ _ 8096 32 (by decide +kernel)
private theorem h8128 : DiscardInterval discardProfile118 discardTable118 8128 8160 :=
  discard_interval_of_check _ _ 8128 32 (by decide +kernel)
private theorem h8160 : DiscardInterval discardProfile118 discardTable118 8160 8192 :=
  discard_interval_of_check _ _ 8160 32 (by decide +kernel)
theorem discard_118_from_7936 : DiscardInterval discardProfile118 discardTable118 7936 8192 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h7936 h7968) (discard_interval_join h8000 h8032)) (discard_interval_join (discard_interval_join h8064 h8096) (discard_interval_join h8128 h8160)))
#print axioms discard_118_from_7936
end Erdos151.Order67.RankTwelveProfile
