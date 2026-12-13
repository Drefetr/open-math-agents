import Order67ThirteenHighTwelveDiscard118Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h768 : DiscardInterval discardProfile118 discardTable118 768 800 :=
  discard_interval_of_check _ _ 768 32 (by decide +kernel)
private theorem h800 : DiscardInterval discardProfile118 discardTable118 800 832 :=
  discard_interval_of_check _ _ 800 32 (by decide +kernel)
private theorem h832 : DiscardInterval discardProfile118 discardTable118 832 864 :=
  discard_interval_of_check _ _ 832 32 (by decide +kernel)
private theorem h864 : DiscardInterval discardProfile118 discardTable118 864 896 :=
  discard_interval_of_check _ _ 864 32 (by decide +kernel)
private theorem h896 : DiscardInterval discardProfile118 discardTable118 896 928 :=
  discard_interval_of_check _ _ 896 32 (by decide +kernel)
private theorem h928 : DiscardInterval discardProfile118 discardTable118 928 960 :=
  discard_interval_of_check _ _ 928 32 (by decide +kernel)
private theorem h960 : DiscardInterval discardProfile118 discardTable118 960 992 :=
  discard_interval_of_check _ _ 960 32 (by decide +kernel)
private theorem h992 : DiscardInterval discardProfile118 discardTable118 992 1024 :=
  discard_interval_of_check _ _ 992 32 (by decide +kernel)
theorem discard_118_from_768 : DiscardInterval discardProfile118 discardTable118 768 1024 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h768 h800) (discard_interval_join h832 h864)) (discard_interval_join (discard_interval_join h896 h928) (discard_interval_join h960 h992)))
#print axioms discard_118_from_768
end Erdos151.Order67.RankTwelveProfile
