import order67_lean.master.SmallStep35
import order67_lean.master.Small2x1486
import order67_lean.master.Small2x1388
import order67_lean.master.Small2x1384
import order67_lean.master.Small2x1382
import order67_lean.master.Small2x1380
import order67_lean.master.Small2x1378
import order67_lean.master.Small2x1376
import order67_lean.master.Small2x1374
import order67_lean.master.Small2x1372
import order67_lean.master.Small2x1370
import order67_lean.master.Small2x1366
import order67_lean.master.Small2x1362
import order67_lean.master.Small2x1356
import order67_lean.master.Small2x1348
import order67_lean.master.Small2x1338
import order67_lean.master.Small2x1322
import order67_lean.master.Small2x1294
import order67_lean.master.Small2x1218

/-! The small-crossing case at 31 active vertices through excess 26.
Successive integral prices force a negative ambient width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

namespace Small35
theorem early (m : Model G 2) : False := by
  have h0 : Selection.width G ≤ 1388 := step m book2_1486 scan2_1486 (by decide) m.small
  have h1 : Selection.width G ≤ 1384 := step m book2_1388 scan2_1388 (by decide) h0
  have h2 : Selection.width G ≤ 1382 := step m book2_1384 scan2_1384 (by decide) h1
  have h3 : Selection.width G ≤ 1380 := step m book2_1382 scan2_1382 (by decide) h2
  have h4 : Selection.width G ≤ 1378 := step m book2_1380 scan2_1380 (by decide) h3
  have h5 : Selection.width G ≤ 1376 := step m book2_1378 scan2_1378 (by decide) h4
  have h6 : Selection.width G ≤ 1374 := step m book2_1376 scan2_1376 (by decide) h5
  have h7 : Selection.width G ≤ 1372 := step m book2_1374 scan2_1374 (by decide) h6
  have h8 : Selection.width G ≤ 1370 := step m book2_1372 scan2_1372 (by decide) h7
  have h9 : Selection.width G ≤ 1366 := step m book2_1370 scan2_1370 (by decide) h8
  have h10 : Selection.width G ≤ 1362 := step m book2_1366 scan2_1366 (by decide) h9
  have h11 : Selection.width G ≤ 1356 := step m book2_1362 scan2_1362 (by decide) h10
  have h12 : Selection.width G ≤ 1348 := step m book2_1356 scan2_1356 (by decide) h11
  have h13 : Selection.width G ≤ 1338 := step m book2_1348 scan2_1348 (by decide) h12
  have h14 : Selection.width G ≤ 1322 := step m book2_1338 scan2_1338 (by decide) h13
  have h15 : Selection.width G ≤ 1294 := step m book2_1322 scan2_1322 (by decide) h14
  have h16 : Selection.width G ≤ 1218 := step m book2_1294 scan2_1294 (by decide) h15
  have h17 : Selection.width G ≤ -4 := step m book2_1218 scan2_1218 (by decide) h16
  have := (Selection.width_even G).1
  omega

end Small35

theorem exclude_small31_early (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (h : Reduction.highCount G = 35)
    (sz : supportSize G = 31) (ex : exc (J G) ≤ 26) (few : crossing G ≤ 7) : False := by
  have band : Small35.band 2 (exc (J G)) := by
    have := f.skip
    have := f.even
    exact ⟨rfl,by omega,ex⟩
  exact Small35.early (Small35.build f l tables stop done h sz band few)

end Erdos151.Order67.Master
