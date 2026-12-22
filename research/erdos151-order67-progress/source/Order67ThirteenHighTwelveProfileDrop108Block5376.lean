import Order67ThirteenHighTwelveProfileDropRecords

namespace Erdos151.Order67.RankTwelveProfile
set_option maxRecDepth 16000
set_option maxHeartbeats 0
private theorem section5376 : DropInterval profile108 columns108 5376 5408 :=
  drop_interval_of_check _ _ 5376 32 (by decide +kernel)
private theorem section5408 : DropInterval profile108 columns108 5408 5440 :=
  drop_interval_of_check _ _ 5408 32 (by decide +kernel)
private theorem section5440 : DropInterval profile108 columns108 5440 5472 :=
  drop_interval_of_check _ _ 5440 32 (by decide +kernel)
private theorem section5472 : DropInterval profile108 columns108 5472 5504 :=
  drop_interval_of_check _ _ 5472 32 (by decide +kernel)
private theorem section5504 : DropInterval profile108 columns108 5504 5536 :=
  drop_interval_of_check _ _ 5504 32 (by decide +kernel)
private theorem section5536 : DropInterval profile108 columns108 5536 5568 :=
  drop_interval_of_check _ _ 5536 32 (by decide +kernel)
private theorem section5568 : DropInterval profile108 columns108 5568 5600 :=
  drop_interval_of_check _ _ 5568 32 (by decide +kernel)
private theorem section5600 : DropInterval profile108 columns108 5600 5632 :=
  drop_interval_of_check _ _ 5600 32 (by decide +kernel)
theorem drop_108_5376 : DropInterval profile108 columns108 5376 5632 :=
  (drop_interval_join (drop_interval_join (drop_interval_join section5376 section5408) (drop_interval_join section5440 section5472)) (drop_interval_join (drop_interval_join section5504 section5536) (drop_interval_join section5568 section5600)))
#print axioms drop_108_5376
end Erdos151.Order67.RankTwelveProfile
