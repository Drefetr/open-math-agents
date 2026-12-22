import order67_lean.master.FivePrice664
import order67_lean.master.FivePrice998
import order67_lean.master.FivePrice1164
import order67_lean.master.FivePrice1248
import order67_lean.master.FivePrice1290
import order67_lean.master.FivePrice1310
import order67_lean.master.FivePrice1330
import order67_lean.master.FivePrice1338
import order67_lean.master.FivePrice1346
import order67_lean.master.FivePrice1350
import order67_lean.master.FivePrice1354
import order67_lean.master.FivePrice1358
import order67_lean.master.FivePrice1360
import order67_lean.master.FivePrice1362
import order67_lean.master.FivePrice1364
import order67_lean.master.FivePrice1366
import order67_lean.master.FivePrice1368
import order67_lean.master.FivePrice1370
import order67_lean.master.FivePrice1372
import order67_lean.master.FivePrice1374
import order67_lean.master.FivePrice1378
import order67_lean.master.FivePrice1452

namespace Erdos151.Order67.Master.FivePrices

theorem prices (w : Int) (lo : 0 ≤ w) (hi : w ≤ 1452) (md : w%2 = 0) :
    ∃ a b, a ≤ w ∧ w ≤ b ∧ Accepts a b := by
  by_cases h664 : w ≤ 664
  · exact ⟨0,664,by omega,h664,check664⟩
  by_cases h998 : w ≤ 998
  · exact ⟨666,998,by omega,h998,check998⟩
  by_cases h1164 : w ≤ 1164
  · exact ⟨1000,1164,by omega,h1164,check1164⟩
  by_cases h1248 : w ≤ 1248
  · exact ⟨1166,1248,by omega,h1248,check1248⟩
  by_cases h1290 : w ≤ 1290
  · exact ⟨1250,1290,by omega,h1290,check1290⟩
  by_cases h1310 : w ≤ 1310
  · exact ⟨1292,1310,by omega,h1310,check1310⟩
  by_cases h1330 : w ≤ 1330
  · exact ⟨1312,1330,by omega,h1330,check1330⟩
  by_cases h1338 : w ≤ 1338
  · exact ⟨1332,1338,by omega,h1338,check1338⟩
  by_cases h1346 : w ≤ 1346
  · exact ⟨1340,1346,by omega,h1346,check1346⟩
  by_cases h1350 : w ≤ 1350
  · exact ⟨1348,1350,by omega,h1350,check1350⟩
  by_cases h1354 : w ≤ 1354
  · exact ⟨1352,1354,by omega,h1354,check1354⟩
  by_cases h1358 : w ≤ 1358
  · exact ⟨1356,1358,by omega,h1358,check1358⟩
  by_cases h1360 : w ≤ 1360
  · exact ⟨1360,1360,by omega,h1360,check1360⟩
  by_cases h1362 : w ≤ 1362
  · exact ⟨1362,1362,by omega,h1362,check1362⟩
  by_cases h1364 : w ≤ 1364
  · exact ⟨1364,1364,by omega,h1364,check1364⟩
  by_cases h1366 : w ≤ 1366
  · exact ⟨1366,1366,by omega,h1366,check1366⟩
  by_cases h1368 : w ≤ 1368
  · exact ⟨1368,1368,by omega,h1368,check1368⟩
  by_cases h1370 : w ≤ 1370
  · exact ⟨1370,1370,by omega,h1370,check1370⟩
  by_cases h1372 : w ≤ 1372
  · exact ⟨1372,1372,by omega,h1372,check1372⟩
  by_cases h1374 : w ≤ 1374
  · exact ⟨1374,1374,by omega,h1374,check1374⟩
  by_cases h1378 : w ≤ 1378
  · exact ⟨1376,1378,by omega,h1378,check1378⟩
  by_cases h1452 : w ≤ 1452
  · exact ⟨1380,1452,by omega,h1452,check1452⟩
  omega

end Erdos151.Order67.Master.FivePrices
