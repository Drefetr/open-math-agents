import order67_lean.master.Wide37Apply
import order67_lean.master.Wide37BandJ0w1370x1370
import order67_lean.master.Wide37BandJ1w1370x1370
import order67_lean.master.Wide37BandJw0x1354
import order67_lean.master.Wide37BandJw1354x1360
import order67_lean.master.Wide37BandJw1360x1363
import order67_lean.master.Wide37BandJw1363x1366
import order67_lean.master.Wide37BandJw1367x1368
import order67_lean.master.Wide37BandJw1372x1378
import order67_lean.master.Wide37BandJw1378x1474

/-! The one-mixed-high case at order 30, and the low-exterior
prices for the large-cut theorem. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
namespace Wide37
theorem coverJ0 : Cover 1 0 30 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandJw0x1354.check0⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandJw1354x1360.check0⟩
  by_cases h2 : w ≤ 1363
  · exact ⟨1360,1363,by omega,h2,BandJw1360x1363.check0⟩
  by_cases h3 : w ≤ 1366
  · exact ⟨1363,1366,by omega,h3,BandJw1363x1366.check0⟩
  by_cases h4 : w ≤ 1368
  · exact ⟨1367,1368,by omega,h4,BandJw1367x1368.check0⟩
  by_cases h5 : w ≤ 1370
  · exact ⟨1370,1370,by omega,h5,BandJ0w1370x1370.check0⟩
  by_cases h6 : w ≤ 1378
  · exact ⟨1372,1378,by omega,h6,BandJw1372x1378.check0⟩
  exact ⟨1378,1474,by omega,ub,BandJw1378x1474.check0⟩

theorem coverJ1 : Cover 1 1 29 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandJw0x1354.check1⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandJw1354x1360.check1⟩
  by_cases h2 : w ≤ 1363
  · exact ⟨1360,1363,by omega,h2,BandJw1360x1363.check1⟩
  by_cases h3 : w ≤ 1366
  · exact ⟨1363,1366,by omega,h3,BandJw1363x1366.check1⟩
  by_cases h4 : w ≤ 1368
  · exact ⟨1367,1368,by omega,h4,BandJw1367x1368.check1⟩
  by_cases h5 : w ≤ 1370
  · exact ⟨1370,1370,by omega,h5,BandJ1w1370x1370.check1⟩
  by_cases h6 : w ≤ 1378
  · exact ⟨1372,1378,by omega,h6,BandJw1372x1378.check1⟩
  exact ⟨1378,1474,by omega,ub,BandJw1378x1474.check1⟩

end Wide37

theorem exclude_single37 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 37)
    (fl : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 28)
    (sz : supportSize G = 30) (mx : count (Initial34.mixed G) = 1)
    (debit : 29 ≤ debt G) : False :=
  Wide37.singleCut Wide37.coverJ1 ⟨a,l,f,stop,done,eq,fl,hi⟩ sz mx debit

end Erdos151.Order67.Master
