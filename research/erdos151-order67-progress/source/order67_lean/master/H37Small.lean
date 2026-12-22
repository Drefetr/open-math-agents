import order67_lean.master.H37LowCheck
import order67_lean.master.H37MixedCheck
import order67_lean.master.H37MixedBand32x1330
import order67_lean.master.H37MixedBand32x1346
import order67_lean.master.H37MixedBand32x1472
import order67_lean.master.H37MixedBand34x1310
import order67_lean.master.H37MixedBand34x1330
import order67_lean.master.H37MixedBand34x1472
import order67_lean.master.H37LowBand24x1360
import order67_lean.master.H37LowBand24x1366
import order67_lean.master.H37LowBand24x1370
import order67_lean.master.H37LowBand24x1372
import order67_lean.master.H37LowBand24x1374
import order67_lean.master.H37LowBand24x1378
import order67_lean.master.H37LowBand24x1480
import order67_lean.master.H37LowBand26x1330
import order67_lean.master.H37LowBand26x1348
import order67_lean.master.H37LowBand26x1480

/-! A positive cut of size at most seven has one exposed vertex.
The low case has 29 actives. In the other case all 30 lows are active
and the exposed vertex is a mixed high. At excess above 28 the order
floor bounds how many live deletions remain in a pure neighbourhood. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

private theorem band32 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (dh : debt G ≤ 57) (five : 5 ≤ crossing G)
    (sz : supportSize G = 30) (lo : 30 ≤ exc (J G)) (high : exc (J G) ≤ 32) : False := by
  have start : 0 ≤ Selection.width G := by
    rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have run := @H37Mixed.exclude G
  by_cases w0 : Selection.width G ≤ 1330
  · exact @run 35 0 1330 32 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band32x1330.check
  by_cases w1 : Selection.width G ≤ 1346
  · exact @run 35 1330 1346 32 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band32x1346.check
  exact @run 35 1346 1472 32 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band32x1472.check

private theorem band34 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (dh : debt G ≤ 57) (five : 5 ≤ crossing G)
    (sz : supportSize G = 30) (lo : 34 ≤ exc (J G)) : False := by
  have start : 0 ≤ Selection.width G := by
    rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have run := @H37Mixed.exclude G
  by_cases w0 : Selection.width G ≤ 1310
  · exact @run 39 0 1310 34 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band34x1310.check
  by_cases w1 : Selection.width G ≤ 1330
  · exact @run 39 1310 1330 34 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band34x1330.check
  exact @run 39 1330 1472 34 f l a.paths fl stop done h sz five few dh
      (by omega) (by omega) (by decide)
      (by omega) (by omega) H37Mixed.Band34x1472.check

private theorem band24 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (dh : debt G ≤ 57) (five : 5 ≤ crossing G)
    (sz : supportSize G = 29) (lo : 22 ≤ exc (J G)) (high : exc (J G) ≤ 28) : False := by
  have start : 0 ≤ Selection.width G := by
    rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have data : H37Low.Data G 27 24 :=
    H37Low.geometry f stop done h sz (by omega) (by omega) five few (by omega)
  have last := data.width
  have run := @H37Low.exclude G 27 24
  by_cases w0 : Selection.width G ≤ 1360
  · exact @run 0 1360 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1360.check
  by_cases w1 : Selection.width G ≤ 1366
  · exact @run 1360 1366 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1366.check
  by_cases w2 : Selection.width G ≤ 1370
  · exact @run 1366 1370 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1370.check
  by_cases w3 : Selection.width G ≤ 1372
  · exact @run 1370 1372 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1372.check
  by_cases w4 : Selection.width G ≤ 1374
  · exact @run 1372 1374 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1374.check
  by_cases w5 : Selection.width G ≤ 1378
  · exact @run 1374 1378 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1378.check
  exact @run 1378 1480 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band24x1480.check

private theorem band26 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (dh : debt G ≤ 57) (five : 5 ≤ crossing G)
    (sz : supportSize G = 29) (lo : 30 ≤ exc (J G)) : False := by
  have start : 0 ≤ Selection.width G := by
    rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have data : H37Low.Data G 35 26 :=
    H37Low.geometry f stop done h sz (by omega) (by omega) five few (by omega)
  have last := data.width
  have run := @H37Low.exclude G 35 26
  by_cases w0 : Selection.width G ≤ 1330
  · exact @run 0 1330 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band26x1330.check
  by_cases w1 : Selection.width G ≤ 1348
  · exact @run 1330 1348 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band26x1348.check
  exact @run 1348 1480 l f stop done data a fl dh (by decide)
      (by omega) (by omega) H37Low.Band26x1480.check

theorem smallCut37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (dh : debt G ≤ 57) :
    (crossing G = 0 ∧ supportSize G = 30) ∨
    (5 ≤ crossing G ∧ supportSize G = 30 ∧ exc (J G) ≤ 28) := by
  have top := f.top
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,_,size⟩
  · exact .inl ⟨zero.1,by omega⟩
  have ev := f.even
  by_cases small : supportSize G = 29
  · have lo := support22 a f fl (by omega)
    exfalso
    by_cases early : exc (J G) ≤ 28
    · exact band24 a l f stop done h fl few dh five small lo early
    exact band26 a l f stop done h fl few dh five small (by omega)
  have sz : supportSize G = 30 := by omega
  by_cases early : exc (J G) ≤ 28
  · exact .inr ⟨five,sz,early⟩
  exfalso
  by_cases mid : exc (J G) ≤ 32
  · exact band32 a l f stop done h fl few dh five sz (by omega) mid
  exact band34 a l f stop done h fl few dh five sz (by omega)

end Erdos151.Order67.Master
