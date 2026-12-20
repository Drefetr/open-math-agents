import order67_lean.master.LowStep
import order67_lean.master.LowTable0
import order67_lean.master.LowTable1
import order67_lean.master.LowTable2
import order67_lean.master.LowTable3
import order67_lean.master.LowTable4
import order67_lean.master.LowTable5
import order67_lean.master.LowTable6
import order67_lean.master.LowTable7
import order67_lean.master.LowTable8
import order67_lean.master.LowTable9
import order67_lean.master.LowTable10
import order67_lean.master.LowTable11
import order67_lean.master.LowTable12

/-! The sequence of integral prices successively improves the width
bound until it becomes negative. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

namespace LowPrice

theorem exclude {G : Host} (m : Model G) : False := by
  have h0 : Selection.width G ≤ 1382 := step m book1480 scan1480 (by decide) m.small
  have h1 : Selection.width G ≤ 1378 := step m book1382 scan1382 (by decide) h0
  have h2 : Selection.width G ≤ 1376 := step m book1378 scan1378 (by decide) h1
  have h3 : Selection.width G ≤ 1374 := step m book1376 scan1376 (by decide) h2
  have h4 : Selection.width G ≤ 1372 := step m book1374 scan1374 (by decide) h3
  have h5 : Selection.width G ≤ 1370 := step m book1372 scan1372 (by decide) h4
  have h6 : Selection.width G ≤ 1368 := step m book1370 scan1370 (by decide) h5
  have h7 : Selection.width G ≤ 1366 := step m book1368 scan1368 (by decide) h6
  have h8 : Selection.width G ≤ 1364 := step m book1366 scan1366 (by decide) h7
  have h9 : Selection.width G ≤ 1362 := step m book1364 scan1364 (by decide) h8
  have h10 : Selection.width G ≤ 1360 := step m book1362 scan1362 (by decide) h9
  have h11 : Selection.width G ≤ 1358 := step m book1360 scan1360 (by decide) h10
  have h12 : Selection.width G ≤ 1354 := step m book1358 scan1358 (by decide) h11
  have h13 : Selection.width G ≤ 1348 := step m book1354 scan1354 (by decide) h12
  have h14 : Selection.width G ≤ 1338 := step m book1348 scan1348 (by decide) h13
  have h15 : Selection.width G ≤ 1324 := step m book1338 scan1338 (by decide) h14
  have h16 : Selection.width G ≤ 1296 := step m book1324 scan1324 (by decide) h15
  have h17 : Selection.width G ≤ 1224 := step m book1296 scan1296 (by decide) h16
  have h18 : Selection.width G ≤ -4 := step m book1224 scan1224 (by decide) h17
  have := (Selection.width_even G).1
  omega

end LowPrice

theorem exclude_low32 {G : Host} (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 34)
    (sz : supportSize G = 32) (ex : exc (J G) ≤ 24)
    (d : debt G ≥ 24) (few : crossing G ≤ 7) : False :=
  LowPrice.exclude (LowPrice.build f l tables stop done h sz ex d few)

end Erdos151.Order67.Master
