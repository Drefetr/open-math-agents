import order67_lean.master.Wide39Apply
import order67_lean.master.Wide39BandDAw1360x1366
import order67_lean.master.Wide39BandDAw1368x1370
import order67_lean.master.Wide39BandDsw1372x1372
import order67_lean.master.Wide39BandDsw1374x1374
import order67_lean.master.Wide39BandDAw1376x1378
import order67_lean.master.Wide39BandDAw1380x1484
import order67_lean.master.Wide39BandB26w1360x1374
import order67_lean.master.Wide39BandB26w1376x1384
import order67_lean.master.Wide39BandB26w1386x1484
import order67_lean.master.Wide39BandH26w0x1358
import order67_lean.master.Wide39BandC26w0x1358
import order67_lean.master.Wide39BandC26w1376x1384
import order67_lean.master.Wide39BandC26w1386x1484
import order67_lean.master.Wide39BandJ26w1360x1374
import order67_lean.master.Wide39BandG26w0x1300
import order67_lean.master.Wide39BandG26w1302x1360
import order67_lean.master.Wide39BandG26w1376x1384
import order67_lean.master.Wide39BandG26w1386x1484

/-! Check all even widths. The caps on the number of double groups
are seven for two mixed vertices, eight for three to five, and nine
for larger counts. From eight onward, interpolate in the mixed count
at fixed width. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
namespace Wide39
theorem cover2 : Cover 2 34 7 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1358
  · exact ⟨0,1358,by omega,t0,BandH26w0x1358.check2⟩
  by_cases t1 : w ≤ 1366
  · exact ⟨1360,1366,by omega,t1,BandDAw1360x1366.check2⟩
  by_cases t2 : w ≤ 1370
  · exact ⟨1368,1370,by omega,t2,BandDAw1368x1370.check2⟩
  by_cases t3 : w ≤ 1372
  · exact ⟨1372,1372,by omega,t3,BandDsw1372x1372.check2⟩
  by_cases t4 : w ≤ 1374
  · exact ⟨1374,1374,by omega,t4,BandDsw1374x1374.check2⟩
  by_cases t5 : w ≤ 1378
  · exact ⟨1376,1378,by omega,t5,BandDAw1376x1378.check2⟩
  exact ⟨1380,1484,by omega,ub,BandDAw1380x1484.check2⟩

theorem cover3 : Cover 3 37 8 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1358
  · exact ⟨0,1358,by omega,t0,BandH26w0x1358.check3⟩
  by_cases t1 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t1,BandB26w1360x1374.check3⟩
  by_cases t2 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t2,BandB26w1376x1384.check3⟩
  exact ⟨1386,1484,by omega,ub,BandB26w1386x1484.check3⟩

theorem cover4 : Cover 4 39 8 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1358
  · exact ⟨0,1358,by omega,t0,BandC26w0x1358.check4⟩
  by_cases t1 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t1,BandJ26w1360x1374.check4⟩
  by_cases t2 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t2,BandC26w1376x1384.check4⟩
  exact ⟨1386,1484,by omega,ub,BandC26w1386x1484.check4⟩

theorem cover5 : Cover 5 41 8 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1358
  · exact ⟨0,1358,by omega,t0,BandC26w0x1358.check5⟩
  by_cases t1 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t1,BandJ26w1360x1374.check5⟩
  by_cases t2 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t2,BandC26w1376x1384.check5⟩
  exact ⟨1386,1484,by omega,ub,BandC26w1386x1484.check5⟩

theorem cover6 : Cover 6 41 9 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1300
  · exact ⟨0,1300,by omega,t0,BandG26w0x1300.check6⟩
  by_cases t1 : w ≤ 1360
  · exact ⟨1302,1360,by omega,t1,BandG26w1302x1360.check6⟩
  by_cases t2 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t2,BandJ26w1360x1374.check6⟩
  by_cases t3 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t3,BandG26w1376x1384.check6⟩
  exact ⟨1386,1484,by omega,ub,BandG26w1386x1484.check6⟩

theorem cover7 : Cover 7 42 9 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1300
  · exact ⟨0,1300,by omega,t0,BandG26w0x1300.check7⟩
  by_cases t1 : w ≤ 1360
  · exact ⟨1302,1360,by omega,t1,BandG26w1302x1360.check7⟩
  by_cases t2 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t2,BandJ26w1360x1374.check7⟩
  by_cases t3 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t3,BandG26w1376x1384.check7⟩
  exact ⟨1386,1484,by omega,ub,BandG26w1386x1484.check7⟩

theorem cover8 (m : Nat) (lo : 8 ≤ m) (hi : m ≤ 31) : Cover m (26+2*(m:Int)) 9 := by
  intro w lb ub even
  by_cases t0 : w ≤ 1300
  · exact ⟨0,1300,by omega,t0,BandG26w0x1300.check8 m lo hi⟩
  by_cases t1 : w ≤ 1360
  · exact ⟨1302,1360,by omega,t1,BandG26w1302x1360.check8 m lo hi⟩
  by_cases t2 : w ≤ 1374
  · exact ⟨1360,1374,by omega,t2,BandJ26w1360x1374.check8 m lo hi⟩
  by_cases t3 : w ≤ 1384
  · exact ⟨1376,1384,by omega,t3,BandG26w1376x1384.check8 m lo hi⟩
  exact ⟨1386,1484,by omega,ub,BandG26w1386x1484.check8 m lo hi⟩


theorem table : Table where
  two := cover2
  three := cover3
  four := cover4
  five := cover5
  six := cover6
  seven := cover7
  large := cover8

end Wide39

theorem exclude_mixed39 {G : Host} (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 39)
    (fl : WitnessCore.OrderFloor G 28) (many : 8 ≤ crossing G) (lo : 26 ≤ exc (J G)) : False :=
  Wide39.many Wide39.table ⟨l,f,stop,done,eq,fl⟩ many lo

#print axioms exclude_mixed39
end Erdos151.Order67.Master
