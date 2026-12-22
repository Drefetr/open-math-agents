import order67_lean.master.PurePrices
import order67_lean.master.PurePrice18_1342
import order67_lean.master.PurePrice18_1354
import order67_lean.master.PurePrice18_1362
import order67_lean.master.PurePrice18_1366
import order67_lean.master.PurePrice18_1370
import order67_lean.master.PurePrice18_1374
import order67_lean.master.PurePrice18_1378
import order67_lean.master.PurePrice18_1382
import order67_lean.master.PurePrice18_1386
import order67_lean.master.PurePrice18_1394
import order67_lean.master.PurePrice18_1406
import order67_lean.master.PurePrice18_1422
import order67_lean.master.PurePrice20_1344
import order67_lean.master.PurePrice20_1352
import order67_lean.master.PurePrice20_1356
import order67_lean.master.PurePrice20_1360
import order67_lean.master.PurePrice20_1364
import order67_lean.master.PurePrice20_1368
import order67_lean.master.PurePrice20_1372
import order67_lean.master.PurePrice20_1376
import order67_lean.master.PurePrice20_1380
import order67_lean.master.PurePrice20_1384
import order67_lean.master.PurePrice20_1388
import order67_lean.master.PurePrice20_1396
import order67_lean.master.PurePrice20_1408
import order67_lean.master.PurePrice20_1424

/-! The pure 33-high price partition. Since width and excess agree
modulo four, a gap of less than four between consecutive intervals
leaves no possible width uncovered. -/
namespace Erdos151.Order67.Master.PurePrices

set_option maxHeartbeats 1200000 in
theorem all_prices (e w : Int) (h : e = 18 ∨ e = 20) (lo : 1341 ≤ w) (hi : w ≤ 1452)
    (md : (w-e)%4 = 0) : ∃ a b, a ≤ w ∧ w ≤ b ∧ Accepts e (decide (e=18)) a b := by
  rcases h with rfl|rfl
  · by_cases h1350 : w ≤ 1350
    · exact ⟨1342,1350,by omega,h1350,check18_1342⟩
    by_cases h1358 : w ≤ 1358
    · exact ⟨1354,1358,by omega,h1358,check18_1354⟩
    by_cases h1362 : w ≤ 1362
    · exact ⟨1362,1362,by omega,h1362,check18_1362⟩
    by_cases h1366 : w ≤ 1366
    · exact ⟨1366,1366,by omega,h1366,check18_1366⟩
    by_cases h1370 : w ≤ 1370
    · exact ⟨1370,1370,by omega,h1370,check18_1370⟩
    by_cases h1374 : w ≤ 1374
    · exact ⟨1374,1374,by omega,h1374,check18_1374⟩
    by_cases h1378 : w ≤ 1378
    · exact ⟨1378,1378,by omega,h1378,check18_1378⟩
    by_cases h1382 : w ≤ 1382
    · exact ⟨1382,1382,by omega,h1382,check18_1382⟩
    by_cases h1390 : w ≤ 1390
    · exact ⟨1386,1390,by omega,h1390,check18_1386⟩
    by_cases h1402 : w ≤ 1402
    · exact ⟨1394,1402,by omega,h1402,check18_1394⟩
    by_cases h1418 : w ≤ 1418
    · exact ⟨1406,1418,by omega,h1418,check18_1406⟩
    by_cases h1450 : w ≤ 1450
    · exact ⟨1422,1450,by omega,h1450,check18_1422⟩
    omega
  · by_cases h1348 : w ≤ 1348
    · exact ⟨1344,1348,by omega,h1348,check20_1344⟩
    by_cases h1352 : w ≤ 1352
    · exact ⟨1352,1352,by omega,h1352,check20_1352⟩
    by_cases h1356 : w ≤ 1356
    · exact ⟨1356,1356,by omega,h1356,check20_1356⟩
    by_cases h1360 : w ≤ 1360
    · exact ⟨1360,1360,by omega,h1360,check20_1360⟩
    by_cases h1364 : w ≤ 1364
    · exact ⟨1364,1364,by omega,h1364,check20_1364⟩
    by_cases h1368 : w ≤ 1368
    · exact ⟨1368,1368,by omega,h1368,check20_1368⟩
    by_cases h1372 : w ≤ 1372
    · exact ⟨1372,1372,by omega,h1372,check20_1372⟩
    by_cases h1376 : w ≤ 1376
    · exact ⟨1376,1376,by omega,h1376,check20_1376⟩
    by_cases h1380 : w ≤ 1380
    · exact ⟨1380,1380,by omega,h1380,check20_1380⟩
    by_cases h1384 : w ≤ 1384
    · exact ⟨1384,1384,by omega,h1384,check20_1384⟩
    by_cases h1392 : w ≤ 1392
    · exact ⟨1388,1392,by omega,h1392,check20_1388⟩
    by_cases h1404 : w ≤ 1404
    · exact ⟨1396,1404,by omega,h1404,check20_1396⟩
    by_cases h1420 : w ≤ 1420
    · exact ⟨1408,1420,by omega,h1420,check20_1408⟩
    by_cases h1452 : w ≤ 1452
    · exact ⟨1424,1452,by omega,h1452,check20_1424⟩
    omega

end Erdos151.Order67.Master.PurePrices
