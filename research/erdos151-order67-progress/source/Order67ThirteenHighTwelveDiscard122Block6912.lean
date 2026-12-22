import Order67ThirteenHighTwelveDiscard122Data

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 32000
set_option maxHeartbeats 0
private theorem h6912 : DiscardInterval discardProfile122 discardTable122 6912 6944 :=
  discard_interval_of_check _ _ 6912 32 (by decide +kernel)
private theorem h6944 : DiscardInterval discardProfile122 discardTable122 6944 6976 :=
  discard_interval_of_check _ _ 6944 32 (by decide +kernel)
private theorem h6976 : DiscardInterval discardProfile122 discardTable122 6976 7008 :=
  discard_interval_of_check _ _ 6976 32 (by decide +kernel)
private theorem h7008 : DiscardInterval discardProfile122 discardTable122 7008 7040 :=
  discard_interval_of_check _ _ 7008 32 (by decide +kernel)
private theorem h7040 : DiscardInterval discardProfile122 discardTable122 7040 7072 :=
  discard_interval_of_check _ _ 7040 32 (by decide +kernel)
private theorem h7072 : DiscardInterval discardProfile122 discardTable122 7072 7104 :=
  discard_interval_of_check _ _ 7072 32 (by decide +kernel)
private theorem h7104 : DiscardInterval discardProfile122 discardTable122 7104 7136 :=
  discard_interval_of_check _ _ 7104 32 (by decide +kernel)
private theorem h7136 : DiscardInterval discardProfile122 discardTable122 7136 7168 :=
  discard_interval_of_check _ _ 7136 32 (by decide +kernel)
theorem discard_122_from_6912 : DiscardInterval discardProfile122 discardTable122 6912 7168 :=
  (discard_interval_join (discard_interval_join (discard_interval_join h6912 h6944) (discard_interval_join h6976 h7008)) (discard_interval_join (discard_interval_join h7040 h7072) (discard_interval_join h7104 h7136)))
#print axioms discard_122_from_6912
end Erdos151.Order67.RankTwelveProfile
