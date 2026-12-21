import order67_lean.master.PlainUse37
import order67_lean.master.BusyCheck37
import order67_lean.master.H37Double

/-! Cover the feasible widths at each excess. Six widths at excess
28 or 30 need the independent bound on the number of double groups. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

set_option maxHeartbeats 3000000

def LowRange (e w : Int) : Prop :=
  (e = 24 ∧ 1364 ≤ w ∧ w ≤ 1396) ∨ (e = 26 ∧ 1370 ≤ w ∧ w ≤ 1390)

private theorem double_cap (f : Facts G) (stop : NoSigning G) (p : Exterior G) :
    Busy.CapDoubles G 7 := by
  have on (v : V) (big : 8 ≤ degree (marked G) v) : active G v := by
    by_contra off
    have := p.pure v off
    have := degree_split G v
    omega
  have empty : count (Initial34.mixed G) = 0 := by
    apply count_empty
    intro v hv
    have off := fun h => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap h) hv.1
    have := p.pure v off
    have := degree_split G v
    have := WitnessCore.support_iff_degree_pos.mp hv.2
    omega
  exact H37.capSeven f stop on (by omega)

private theorem cut24 {e d w : Int} (v : Viable e d w) (eq : e = 24)
    (z0 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1330 ∨ 1350 < w)
    (z1 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1352 ∨ 1356 < w)
    (z2 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1360 ∨ 1360 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  unfold LowRange
  omega

private theorem cut26 {e d w : Int} (v : Viable e d w) (eq : e = 26)
    (z0 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1330 ∨ 1350 < w)
    (z1 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1352 ∨ 1356 < w)
    (z2 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1358 ∨ 1358 < w)
    (z3 : e < 26 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1362 ∨ 1362 < w)
    (z4 : e < 26 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1366 ∨ 1366 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4
  unfold LowRange
  omega

private theorem cut28 {e d w : Int} (v : Viable e d w) (eq : e = 28)
    (z0 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1330 ∨ 1350 < w)
    (z1 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1352 ∨ 1356 < w)
    (z2 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1360 ∨ 1360 < w)
    (z3 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1328 ∨ 1344 < w)
    (z4 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1364 ∨ 1364 < w)
    (z5 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1368 ∨ 1368 < w)
    (x1372 : w ≠ 1372)
    (x1376 : w ≠ 1376)
    (x1380 : w ≠ 1380)
    (x1384 : w ≠ 1384)
    (x1388 : w ≠ 1388)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  unfold LowRange
  omega

private theorem cut30 {e d w : Int} (v : Viable e d w) (eq : e = 30)
    (z0 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1328 ∨ 1344 < w)
    (z1 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1346 ∨ 1354 < w)
    (z2 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1356 ∨ 1358 < w)
    (z3 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1360 ∨ 1362 < w)
    (z4 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1366 ∨ 1366 < w)
    (z5 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1370 ∨ 1370 < w)
    (z6 : e < 30 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1374 ∨ 1374 < w)
    (z7 : e < 30 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1382 ∨ 1382 < w)
    (x1378 : w ≠ 1378)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5 z6 z7
  unfold LowRange
  omega

private theorem cut32 {e d w : Int} (v : Viable e d w) (eq : e = 32)
    (z0 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1332 ∨ 1348 < w)
    (z1 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1352 ∨ 1360 < w)
    (z2 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1364 ∨ 1368 < w)
    (z3 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1372 ∨ 1376 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3
  unfold LowRange
  omega

private theorem cut34 {e d w : Int} (v : Viable e d w) (eq : e = 34)
    (z0 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1328 ∨ 1344 < w)
    (z1 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1346 ∨ 1354 < w)
    (z2 : e < 34 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1362 ∨ 1366 < w)
    (z3 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1356 ∨ 1358 < w)
    (z4 : e < 28 ∨ hitCap 2 < e ∨ missCap 2 < e ∨ w < 1370 ∨ 1370 < w)
    (z5 : e < 34 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1326 ∨ 1330 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  unfold LowRange
  omega

private theorem cut36 {e d w : Int} (v : Viable e d w) (eq : e = 36)
    (z0 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1332 ∨ 1348 < w)
    (z1 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1352 ∨ 1360 < w)
    (z2 : e < 32 ∨ hitCap 2 < e ∨ missCap 3 < e ∨ w < 1364 ∨ 1368 < w)
    (z3 : e < 34 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1326 ∨ 1330 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3
  unfold LowRange
  omega

private theorem cut38 {e d w : Int} (v : Viable e d w) (eq : e = 38)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1354 ∨ 1362 < w)
    (z1 : e < 34 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1326 ∨ 1330 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1340 ∨ 1342 < w)
    (z4 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1344 ∨ 1346 < w)
    (z5 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1348 ∨ 1352 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  unfold LowRange
  omega

private theorem cut40 {e d w : Int} (v : Viable e d w) (eq : e = 40)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1348 ∨ 1352 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    (z4 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1340 ∨ 1342 < w)
    (z5 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1344 ∨ 1346 < w)
    (z6 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1354 ∨ 1362 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5 z6
  unfold LowRange
  omega

private theorem cut42 {e d w : Int} (v : Viable e d w) (eq : e = 42)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1340 ∨ 1342 < w)
    (z4 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1344 ∨ 1346 < w)
    (z5 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1348 ∨ 1352 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4 z5
  unfold LowRange
  omega

private theorem cut44 {e d w : Int} (v : Viable e d w) (eq : e = 44)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1340 ∨ 1342 < w)
    (z4 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1344 ∨ 1346 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3 z4
  unfold LowRange
  omega

private theorem cut46 {e d w : Int} (v : Viable e d w) (eq : e = 46)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    (z3 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1340 ∨ 1342 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2 z3
  unfold LowRange
  omega

private theorem cut48 {e d w : Int} (v : Viable e d w) (eq : e = 48)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    (z2 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1334 ∨ 1338 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1 z2
  unfold LowRange
  omega

private theorem cut50 {e d w : Int} (v : Viable e d w) (eq : e = 50)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1
  unfold LowRange
  omega

private theorem cut52 {e d w : Int} (v : Viable e d w) (eq : e = 52)
    (z0 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1292 ∨ 1316 < w)
    (z1 : e < 36 ∨ hitCap 3 < e ∨ missCap 3 < e ∨ w < 1318 ∨ 1332 < w)
    : LowRange e w := by
  subst e
  obtain ⟨_,_,_,deb,_,res,floor,price⟩ := v
  simp [minWidth, hitCap, missCap] at floor z0 z1
  unfold LowRange
  omega

theorem apply_plain37 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (lo : 24 ≤ exc (J G)) (hi : exc (J G) ≤ 52) (ub : debt G ≤ 57)
    (c24_1_1_1330_1350 : Accepts 24 160 1330 1350 1 1)
    (c24_1_1_1352_1356 : Accepts 24 160 1352 1356 1 1)
    (c24_1_1_1358_1358 : Accepts 24 160 1358 1358 1 1)
    (c24_1_1_1360_1360 : Accepts 24 160 1360 1360 1 1)
    (c26_1_1_1362_1362 : Accepts 26 160 1362 1362 1 1)
    (c26_1_1_1366_1366 : Accepts 26 160 1366 1366 1 1)
    (c28_2_2_1328_1344 : Accepts 28 160 1328 1344 2 2)
    (c28_2_2_1346_1354 : Accepts 28 160 1346 1354 2 2)
    (c28_2_2_1356_1358 : Accepts 28 160 1356 1358 2 2)
    (c28_2_2_1360_1362 : Accepts 28 160 1360 1362 2 2)
    (c28_2_2_1364_1364 : Accepts 28 160 1364 1364 2 2)
    (c28_2_2_1366_1366 : Accepts 28 160 1366 1366 2 2)
    (c28_2_2_1368_1368 : Accepts 28 160 1368 1368 2 2)
    (c28_2_2_1370_1370 : Accepts 28 160 1370 1370 2 2)
    (c30_2_2_1374_1374 : Accepts 30 160 1374 1374 2 2)
    (c30_2_2_1382_1382 : Accepts 30 160 1382 1382 2 2)
    (c32_2_3_1332_1348 : Accepts 32 160 1332 1348 2 3)
    (c32_2_3_1352_1360 : Accepts 32 160 1352 1360 2 3)
    (c32_2_3_1364_1368 : Accepts 32 160 1364 1368 2 3)
    (c32_2_3_1372_1376 : Accepts 32 160 1372 1376 2 3)
    (c34_3_3_1326_1330 : Accepts 34 160 1326 1330 3 3)
    (c34_3_3_1362_1366 : Accepts 34 160 1362 1366 3 3)
    (c36_3_3_1292_1316 : Accepts 36 160 1292 1316 3 3)
    (c36_3_3_1318_1332 : Accepts 36 160 1318 1332 3 3)
    (c36_3_3_1334_1338 : Accepts 36 160 1334 1338 3 3)
    (c36_3_3_1340_1342 : Accepts 36 160 1340 1342 3 3)
    (c36_3_3_1344_1346 : Accepts 36 160 1344 1346 3 3)
    (c36_3_3_1348_1352 : Accepts 36 160 1348 1352 3 3)
    (c36_3_3_1354_1362 : Accepts 36 160 1354 1362 3 3)
    (b28_1372_7 : Busy.Accepts 7 28 1372 28)
    (b28_1376_7 : Busy.Accepts 7 28 1376 28)
    (b28_1380_7 : Busy.Accepts 7 28 1380 28)
    (b28_1384_7 : Busy.Accepts 7 28 1384 28)
    (b28_1388_7 : Busy.Accepts 7 28 1388 28)
    (b30_1378_7 : Busy.Accepts 7 30 1378 30) :
    LowRange (exc (J G)) (Selection.width G) := by
  have v := viable37 l f stop done h p hi ub
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have extra {e w : Int} (he : exc (J G) = e) (he' : 28 ≤ e ∧ e ≤ 30)
      (cert : Busy.Accepts 7 e w e) : Selection.width G ≠ w := by
    intro hw
    have can : ∀ x, high G x → 2 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) :=
      hit37 a f p fl (by omega) (by omega) (by omega)
    have span := short37 (miss := 2) a f p fl (by omega) (by omega) (by omega)
    have rt : RootAt G 2 2 := rootAt l f p can span (by decide)
    have := v.debt
    exact Busy.exclude (double_cap f stop p) f stop done h p src.pure rt (plain l f done p can)
      he hw (by omega) cert
  have step24 (eq : exc (J G) = 24) := cut24 v eq
    (skip37 a l f stop done h fl p src.pure c24_1_1_1330_1350)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1352_1356)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1360_1360)
  have step26 (eq : exc (J G) = 26) := cut26 v eq
    (skip37 a l f stop done h fl p src.pure c24_1_1_1330_1350)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1352_1356)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1358_1358)
    (skip37 a l f stop done h fl p src.pure c26_1_1_1362_1362)
    (skip37 a l f stop done h fl p src.pure c26_1_1_1366_1366)
  have step28 (eq : exc (J G) = 28) := cut28 v eq
    (skip37 a l f stop done h fl p src.pure c24_1_1_1330_1350)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1352_1356)
    (skip37 a l f stop done h fl p src.pure c24_1_1_1360_1360)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1328_1344)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1364_1364)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1368_1368)
    (extra eq (by decide) b28_1372_7)
    (extra eq (by decide) b28_1376_7)
    (extra eq (by decide) b28_1380_7)
    (extra eq (by decide) b28_1384_7)
    (extra eq (by decide) b28_1388_7)
  have step30 (eq : exc (J G) = 30) := cut30 v eq
    (skip37 a l f stop done h fl p src.pure c28_2_2_1328_1344)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1346_1354)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1356_1358)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1360_1362)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1366_1366)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1370_1370)
    (skip37 a l f stop done h fl p src.pure c30_2_2_1374_1374)
    (skip37 a l f stop done h fl p src.pure c30_2_2_1382_1382)
    (extra eq (by decide) b30_1378_7)
  have step32 (eq : exc (J G) = 32) := cut32 v eq
    (skip37 a l f stop done h fl p src.pure c32_2_3_1332_1348)
    (skip37 a l f stop done h fl p src.pure c32_2_3_1352_1360)
    (skip37 a l f stop done h fl p src.pure c32_2_3_1364_1368)
    (skip37 a l f stop done h fl p src.pure c32_2_3_1372_1376)
  have step34 (eq : exc (J G) = 34) := cut34 v eq
    (skip37 a l f stop done h fl p src.pure c28_2_2_1328_1344)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1346_1354)
    (skip37 a l f stop done h fl p src.pure c34_3_3_1362_1366)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1356_1358)
    (skip37 a l f stop done h fl p src.pure c28_2_2_1370_1370)
    (skip37 a l f stop done h fl p src.pure c34_3_3_1326_1330)
  have step36 (eq : exc (J G) = 36) := cut36 v eq
    (skip37 a l f stop done h fl p src.pure c32_2_3_1332_1348)
    (skip37 a l f stop done h fl p src.pure c32_2_3_1352_1360)
    (skip37 a l f stop done h fl p src.pure c32_2_3_1364_1368)
    (skip37 a l f stop done h fl p src.pure c34_3_3_1326_1330)
  have step38 (eq : exc (J G) = 38) := cut38 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1354_1362)
    (skip37 a l f stop done h fl p src.pure c34_3_3_1326_1330)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1340_1342)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1344_1346)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1348_1352)
  have step40 (eq : exc (J G) = 40) := cut40 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1348_1352)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1340_1342)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1344_1346)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1354_1362)
  have step42 (eq : exc (J G) = 42) := cut42 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1340_1342)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1344_1346)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1348_1352)
  have step44 (eq : exc (J G) = 44) := cut44 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1340_1342)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1344_1346)
  have step46 (eq : exc (J G) = 46) := cut46 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1340_1342)
  have step48 (eq : exc (J G) = 48) := cut48 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1334_1338)
  have step50 (eq : exc (J G) = 50) := cut50 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
  have step52 (eq : exc (J G) = 52) := cut52 v eq
    (skip37 a l f stop done h fl p src.pure c36_3_3_1292_1316)
    (skip37 a l f stop done h fl p src.pure c36_3_3_1318_1332)
  have := v.even
  by_contra bad
  have h24 : exc (J G) ≠ 24 := fun g => bad (step24 g)
  have h26 : exc (J G) ≠ 26 := fun g => bad (step26 g)
  have h28 : exc (J G) ≠ 28 := fun g => bad (step28 g)
  have h30 : exc (J G) ≠ 30 := fun g => bad (step30 g)
  have h32 : exc (J G) ≠ 32 := fun g => bad (step32 g)
  have h34 : exc (J G) ≠ 34 := fun g => bad (step34 g)
  have h36 : exc (J G) ≠ 36 := fun g => bad (step36 g)
  have h38 : exc (J G) ≠ 38 := fun g => bad (step38 g)
  have h40 : exc (J G) ≠ 40 := fun g => bad (step40 g)
  have h42 : exc (J G) ≠ 42 := fun g => bad (step42 g)
  have h44 : exc (J G) ≠ 44 := fun g => bad (step44 g)
  have h46 : exc (J G) ≠ 46 := fun g => bad (step46 g)
  have h48 : exc (J G) ≠ 48 := fun g => bad (step48 g)
  have h50 : exc (J G) ≠ 50 := fun g => bad (step50 g)
  have h52 : exc (J G) ≠ 52 := fun g => bad (step52 g)
  omega

end Erdos151.Order67.Master.Spend37
