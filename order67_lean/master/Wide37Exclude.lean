import order67_lean.master.Wide37Single
import order67_lean.master.Wide37BandKw0x1354
import order67_lean.master.Wide37BandKw1354x1360
import order67_lean.master.Wide37BandKw1360x1366
import order67_lean.master.Wide37BandKw1367x1368
import order67_lean.master.Wide37BandKw1369x1372
import order67_lean.master.Wide37BandKw1372x1378
import order67_lean.master.Wide37BandKw1378x1474
import order67_lean.master.Wide37BandLw0x1354
import order67_lean.master.Wide37BandLw1354x1366
import order67_lean.master.Wide37BandLw1366x1378
import order67_lean.master.Wide37BandLw1378x1474
import order67_lean.master.Wide37BandMw0x1354
import order67_lean.master.Wide37BandMw1354x1366
import order67_lean.master.Wide37BandMw1366x1378
import order67_lean.master.Wide37BandMw1378x1474
import order67_lean.master.Wide37BandNw0x1354
import order67_lean.master.Wide37BandNw1354x1360
import order67_lean.master.Wide37BandNw1360x1363
import order67_lean.master.Wide37BandNw1363x1366
import order67_lean.master.Wide37BandNw1366x1372
import order67_lean.master.Wide37BandNw1372x1378
import order67_lean.master.Wide37BandNw1378x1474
import order67_lean.master.Wide37BandPw0x1354
import order67_lean.master.Wide37BandPw1354x1366
import order67_lean.master.Wide37BandPw1366x1378
import order67_lean.master.Wide37BandPw1378x1474
import order67_lean.master.Wide37BandRw0x1354
import order67_lean.master.Wide37BandRw1354x1360
import order67_lean.master.Wide37BandRw1360x1366
import order67_lean.master.Wide37BandRw1366x1378
import order67_lean.master.Wide37BandRw1378x1474
import order67_lean.master.Wide37BandSw0x1354
import order67_lean.master.Wide37BandSw1354x1366
import order67_lean.master.Wide37BandSw1366x1378
import order67_lean.master.Wide37BandSw1378x1474

/-! Final width interval cover for all marked cuts of size
at least eight at 37 highs, under the reduced exposure bound. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
namespace Wide37
theorem coverK2 : Cover 1 2 30 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandKw0x1354.check2⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandKw1354x1360.check2⟩
  by_cases h2 : w ≤ 1366
  · exact ⟨1360,1366,by omega,h2,BandKw1360x1366.check2⟩
  by_cases h3 : w ≤ 1368
  · exact ⟨1367,1368,by omega,h3,BandKw1367x1368.check2⟩
  by_cases h4 : w ≤ 1372
  · exact ⟨1369,1372,by omega,h4,BandKw1369x1372.check2⟩
  by_cases h5 : w ≤ 1378
  · exact ⟨1372,1378,by omega,h5,BandKw1372x1378.check2⟩
  exact ⟨1378,1474,by omega,ub,BandKw1378x1474.check2⟩

theorem coverL0 : Cover 1 0 33 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandLw0x1354.check0⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandLw1354x1366.check0⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandLw1366x1378.check0⟩
  exact ⟨1378,1474,by omega,ub,BandLw1378x1474.check0⟩

theorem coverL1 : Cover 1 1 33 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandLw0x1354.check1⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandLw1354x1366.check1⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandLw1366x1378.check1⟩
  exact ⟨1378,1474,by omega,ub,BandLw1378x1474.check1⟩

theorem coverL2 : Cover 1 2 33 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandLw0x1354.check2⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandLw1354x1366.check2⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandLw1366x1378.check2⟩
  exact ⟨1378,1474,by omega,ub,BandLw1378x1474.check2⟩

theorem coverL3 : Cover 1 3 33 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandLw0x1354.check3⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandLw1354x1366.check3⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandLw1366x1378.check3⟩
  exact ⟨1378,1474,by omega,ub,BandLw1378x1474.check3⟩

theorem coverM4 : Cover 1 4 35 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandMw0x1354.check4⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandMw1354x1366.check4⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandMw1366x1378.check4⟩
  exact ⟨1378,1474,by omega,ub,BandMw1378x1474.check4⟩

theorem coverM5 : Cover 1 5 37 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandMw0x1354.check5⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandMw1354x1366.check5⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandMw1366x1378.check5⟩
  exact ⟨1378,1474,by omega,ub,BandMw1378x1474.check5⟩

theorem coverM6 : Cover 1 6 37 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandMw0x1354.check6⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandMw1354x1366.check6⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandMw1366x1378.check6⟩
  exact ⟨1378,1474,by omega,ub,BandMw1378x1474.check6⟩

theorem coverN0 : Cover 2 0 30 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandNw0x1354.check0⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandNw1354x1360.check0⟩
  by_cases h2 : w ≤ 1363
  · exact ⟨1360,1363,by omega,h2,BandNw1360x1363.check0⟩
  by_cases h3 : w ≤ 1366
  · exact ⟨1363,1366,by omega,h3,BandNw1363x1366.check0⟩
  by_cases h4 : w ≤ 1372
  · exact ⟨1366,1372,by omega,h4,BandNw1366x1372.check0⟩
  by_cases h5 : w ≤ 1378
  · exact ⟨1372,1378,by omega,h5,BandNw1372x1378.check0⟩
  exact ⟨1378,1474,by omega,ub,BandNw1378x1474.check0⟩

theorem coverP0 : Cover 2 0 33 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandPw0x1354.check0⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandPw1354x1366.check0⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandPw1366x1378.check0⟩
  exact ⟨1378,1474,by omega,ub,BandPw1378x1474.check0⟩

theorem coverP1 : Cover 2 1 34 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandPw0x1354.check1⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandPw1354x1366.check1⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandPw1366x1378.check1⟩
  exact ⟨1378,1474,by omega,ub,BandPw1378x1474.check1⟩

theorem coverP2 : Cover 2 2 35 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandPw0x1354.check2⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandPw1354x1366.check2⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandPw1366x1378.check2⟩
  exact ⟨1378,1474,by omega,ub,BandPw1378x1474.check2⟩

theorem coverR1 : Cover 2 1 32 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandRw0x1354.check1⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandRw1354x1360.check1⟩
  by_cases h2 : w ≤ 1366
  · exact ⟨1360,1366,by omega,h2,BandRw1360x1366.check1⟩
  by_cases h3 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h3,BandRw1366x1378.check1⟩
  exact ⟨1378,1474,by omega,ub,BandRw1378x1474.check1⟩

theorem coverR2 : Cover 2 2 34 7 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandRw0x1354.check2⟩
  by_cases h1 : w ≤ 1360
  · exact ⟨1354,1360,by omega,h1,BandRw1354x1360.check2⟩
  by_cases h2 : w ≤ 1366
  · exact ⟨1360,1366,by omega,h2,BandRw1360x1366.check2⟩
  by_cases h3 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h3,BandRw1366x1378.check2⟩
  exact ⟨1378,1474,by omega,ub,BandRw1378x1474.check2⟩

theorem coverS3 : Cover 2 3 36 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandSw0x1354.check3⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandSw1354x1366.check3⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandSw1366x1378.check3⟩
  exact ⟨1378,1474,by omega,ub,BandSw1378x1474.check3⟩

theorem coverS4 : Cover 2 4 36 9 := by
  intro w lb ub even
  by_cases h0 : w ≤ 1354
  · exact ⟨0,1354,by omega,h0,BandSw0x1354.check4⟩
  by_cases h1 : w ≤ 1366
  · exact ⟨1354,1366,by omega,h1,BandSw1354x1366.check4⟩
  by_cases h2 : w ≤ 1378
  · exact ⟨1366,1378,by omega,h2,BandSw1366x1378.check4⟩
  exact ⟨1378,1474,by omega,ub,BandSw1378x1474.check4⟩

theorem table : Table where
  cJ0 := coverJ0
  cJ1 := coverJ1
  cK2 := coverK2
  cL0 := coverL0
  cL1 := coverL1
  cL2 := coverL2
  cL3 := coverL3
  cM4 := coverM4
  cM5 := coverM5
  cM6 := coverM6
  cN0 := coverN0
  cP0 := coverP0
  cP1 := coverP1
  cP2 := coverP2
  cR1 := coverR1
  cR2 := coverR2
  cS3 := coverS3
  cS4 := coverS4

end Wide37

theorem exclude_many37 {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 37)
    (fl : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 28)
    (many : 8 ≤ crossing G) (lo : 22 ≤ exc (J G)) (n : count (exposed G) ≤ 6) : False :=
  Wide37.many Wide37.table ⟨a,l,f,stop,done,eq,fl,hi⟩ many lo n

end Erdos151.Order67.Master
