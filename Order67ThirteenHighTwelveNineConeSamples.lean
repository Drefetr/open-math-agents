import Order67ThirteenHighTwelveNineConeData

namespace Erdos151.Order67.RankTwelveSupport
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def nine_probe_217 : NineConeRecord := ⟨#[0,32,32,64,128,6,264,272,192],[(31,42850), (87,13), (143,13), (199,13), (271,2658), (279,2658), (283,166), (285,166), (286,2658), (287,2658), (313,10)]⟩
theorem nine_probe_217_covers : nineRecordCovers nine_probe_217 = true := by decide +kernel
theorem nine_probe_217_replays : nineRecordReplays nine_probe_217 = true := by decide +kernel
#print axioms nine_probe_217_replays

def nine_probe_421 : NineConeRecord := ⟨#[2,1,16,16,12,192,288,288,192],[(205,212), (206,212), (301,42289), (302,42290)]⟩
theorem nine_probe_421_covers : nineRecordCovers nine_probe_421 = true := by decide +kernel
theorem nine_probe_421_replays : nineRecordReplays nine_probe_421 = true := by decide +kernel
#print axioms nine_probe_421_replays

def nine_probe_1896 : NineConeRecord := ⟨#[480,480,480,480,480,31,31,31,31],[(31,10)]⟩
theorem nine_probe_1896_covers : nineRecordCovers nine_probe_1896 = true := by decide +kernel
theorem nine_probe_1896_replays : nineRecordReplays nine_probe_1896 = true := by decide +kernel
#print axioms nine_probe_1896_replays

def nine_probe_1800 : NineConeRecord := ⟨#[256,256,256,256,96,144,144,352,143],[(31,212), (47,2677), (79,2661), (103,165), (107,165), (109,165), (110,165), (111,165), (143,213), (151,13), (155,13), (157,13), (158,13), (159,41761)]⟩
theorem nine_probe_1800_covers : nineRecordCovers nine_probe_1800 = true := by decide +kernel
theorem nine_probe_1800_replays : nineRecordReplays nine_probe_1800 = true := by decide +kernel
#print axioms nine_probe_1800_replays

end Erdos151.Order67.RankTwelveSupport
