import order67_lean.master.Wide38Apply
import order67_lean.master.Wide38BandDw0x1360
import order67_lean.master.Wide38BandDw1362x1372
import order67_lean.master.Wide38BandDw1374x1382
import order67_lean.master.Wide38BandDw1384x1480
import order67_lean.master.Wide38BandEw0x1360
import order67_lean.master.Wide38BandEw1362x1372
import order67_lean.master.Wide38BandEw1374x1382
import order67_lean.master.Wide38BandEw1384x1480
import order67_lean.master.Wide38BandFw0x1360
import order67_lean.master.Wide38BandFw1362x1372
import order67_lean.master.Wide38BandFw1374x1382
import order67_lean.master.Wide38BandFw1384x1480

/-! Final width interval cover for the large cut with mixed highs. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
namespace Wide38
theorem coverD3 : Cover 3 37 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandDw0x1360.check3⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandDw1362x1372.check3⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandDw1374x1382.check3⟩
  exact ⟨1384,1480,by omega,ub,BandDw1384x1480.check3⟩

theorem coverD4 : Cover 4 39 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandDw0x1360.check4⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandDw1362x1372.check4⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandDw1374x1382.check4⟩
  exact ⟨1384,1480,by omega,ub,BandDw1384x1480.check4⟩

theorem coverD5 : Cover 5 41 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandDw0x1360.check5⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandDw1362x1372.check5⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandDw1374x1382.check5⟩
  exact ⟨1384,1480,by omega,ub,BandDw1384x1480.check5⟩

theorem coverE1 : Cover 1 34 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandEw0x1360.check1⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandEw1362x1372.check1⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandEw1374x1382.check1⟩
  exact ⟨1384,1480,by omega,ub,BandEw1384x1480.check1⟩

theorem coverE2 : Cover 2 34 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandEw0x1360.check2⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandEw1362x1372.check2⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandEw1374x1382.check2⟩
  exact ⟨1384,1480,by omega,ub,BandEw1384x1480.check2⟩

theorem coverF1 : Cover 1 37 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandFw0x1360.check1⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandFw1362x1372.check1⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandFw1374x1382.check1⟩
  exact ⟨1384,1480,by omega,ub,BandFw1384x1480.check1⟩

theorem coverF2 : Cover 2 38 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1360
  · exact ⟨0,1360,by omega,h0,BandFw0x1360.check2⟩
  by_cases h1 : w ≤ 1372
  · exact ⟨1362,1372,by omega,h1,BandFw1362x1372.check2⟩
  by_cases h2 : w ≤ 1382
  · exact ⟨1374,1382,by omega,h2,BandFw1374x1382.check2⟩
  exact ⟨1384,1480,by omega,ub,BandFw1384x1480.check2⟩

theorem table : Table where
  cD3 := coverD3
  cD4 := coverD4
  cD5 := coverD5
  cE1 := coverE1
  cE2 := coverE2
  cF1 := coverF1
  cF2 := coverF2

end Wide38

theorem exclude_mixed38 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 38)
    (fl : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 32)
    (many : 8 ≤ crossing G) (lo : 26 ≤ exc (J G)) (n : count (exposed G) ≤ 5)
    (mixed : 1 ≤ count (Initial34.mixed G)) : False :=
  Wide38.many Wide38.table ⟨a,l,f,stop,done,eq,fl,hi⟩ many lo n mixed

end Erdos151.Order67.Master
