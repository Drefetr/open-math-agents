import order67_lean.master.PlainUse36
import order67_lean.master.BusyCheck36

/-! Prices for low excess. At excess 24 a surviving exterior must attain
the degree cap at every active vertex, with a twelve having seven
double groups and three uncovered outsiders. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

def SmallCase (G : Host) : Prop :=
  exc (J G) ≤ 20 ∨
  (exc (J G) = 22 ∧ 1366 ≤ Selection.width G ∧ Selection.width G ≤ 1386) ∨
  (exc (J G) = 24 ∧ debt G = 24 ∧
    (Selection.width G = 1372 ∨ Selection.width G = 1376 ∨ Selection.width G = 1380) ∧
    Busy.CapDoubles G 7 ∧
    ∃ x, Reduction.bareDegree G x = 12 ∧ noContact G x = 3 ∧ count (double35 G x) = 7)

set_option maxHeartbeats 3000000

private theorem small_width {e d w : Int} (v : Viable e d w)
    (lo : 22 ≤ e) (hi : e ≤ 26)
    (t0 : e < 22 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 0 ∨ 1350 < w)
    (t1 : e < 22 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1352 ∨ 1354 < w)
    (t2 : e < 22 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1356 ∨ 1358 < w)
    (t3 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1360 ∨ 1362 < w)
    (t4 : e < 24 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1364 ∨ 1364 < w)
    (t5 : e < 26 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1366 ∨ 1366 < w)
    (t6 : e < 26 ∨ hitCap 1 < e ∨ missCap 1 < e ∨ w < 1370 ∨ 1370 < w)
    : (e = 22 ∧ 1362 ≤ w ∧ w ≤ 1390) ∨
      (e = 24 ∧ 1368 ≤ w ∧ w ≤ 1384) ∨ (e = 26 ∧ 1374 ≤ w ∧ w ≤ 1382) := by
  obtain ⟨_,_,even,le,_,res,floor,price⟩ := v
  have options : e = 22 ∨ e = 24 ∨ e = 26 := by omega
  rcases options with rfl|rfl|rfl <;>
    simp [minWidth,hitCap,missCap] at floor t0 t1 t2 t3 t4 t5 t6 <;> omega

theorem apply_busy36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G)
    (v : Viable (exc (J G)) (debt G) (Selection.width G)) (hi : exc (J G) ≤ 26)
    (eight : Busy.CapDoubles G 8)
    (seven : shortfall G (active G) ≤ 1 → Busy.CapDoubles G 7)
    (c22_1_1_0_1350 : Accepts 22 160 0 1350 1 1)
    (c22_1_1_1352_1354 : Accepts 22 160 1352 1354 1 1)
    (c22_1_1_1356_1358 : Accepts 22 160 1356 1358 1 1)
    (c24_1_1_1360_1362 : Accepts 24 160 1360 1362 1 1)
    (c24_1_1_1364_1364 : Accepts 24 160 1364 1364 1 1)
    (c26_1_1_1366_1366 : Accepts 26 160 1366 1366 1 1)
    (c26_1_1_1370_1370 : Accepts 26 160 1370 1370 1 1)
    (b26_1374_9 : Busy.Accepts 9 26 1374 26)
    (b26_1378_7 : Busy.Accepts 7 26 1378 26)
    (b26_1382_8 : Busy.Accepts 8 26 1382 26)
    (b24_1368_9 : Busy.Accepts 9 24 1368 24)
    (b24_1372_6 : Busy.Accepts 6 24 1372 24)
    (b24_1376_6 : Busy.Accepts 6 24 1376 24)
    (b24_1380_6 : Busy.Accepts 6 24 1380 24)
    (b24_1384_7 : Busy.Accepts 7 24 1384 24)
    (b24_1372_9_1 : Busy.Accepts 9 24 1372 25)
    (b24_1376_8_2 : Busy.Accepts 8 24 1376 26)
    (b24_1376_7_1 : Busy.Accepts 7 24 1376 25)
    (b24_1380_9_2 : Busy.Accepts 9 24 1380 26)
    (b24_1380_7_1 : Busy.Accepts 7 24 1380 25)
    (b22_1362_9 : Busy.Accepts 9 22 1362 22)
    (b22_1390_7 : Busy.Accepts 7 22 1390 22)
    : SmallCase G := by
  by_cases low : exc (J G) ≤ 20
  · exact .inl low
  have even := v.even
  have price := v.price
  have res := v.residue
  have le := v.debt
  have de := debt_identity G
  rw [crossing_identity f.free,p.noCross] at de
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can : ∀ x, high G x → 1 ≤ Selection.r G x → Colourable (inherited G (highExterior G x)) := by
    apply hit36 f p fl <;> omega
  have span : ∀ Q, Witness G Q → supportSize G + 1 ≤ order Q + min 1 4 := by
    apply short36 f p fl <;> omega
  have root := rootAt l f p (miss := 1) can span fl (by omega)
  have slopes := plain l f done p can
  have nine : Busy.CapDoubles G 9 := fun x hx hz => Nat.le_trans (eight x hx hz) (by decide)
  have bands := small_width v (by omega) hi
    (skip36 l f stop done h fl p src.pure c22_1_1_0_1350)
    (skip36 l f stop done h fl p src.pure c22_1_1_1352_1354)
    (skip36 l f stop done h fl p src.pure c22_1_1_1356_1358)
    (skip36 l f stop done h fl p src.pure c24_1_1_1360_1362)
    (skip36 l f stop done h fl p src.pure c24_1_1_1364_1364)
    (skip36 l f stop done h fl p src.pure c26_1_1_1366_1366)
    (skip36 l f stop done h fl p src.pure c26_1_1_1370_1370)
  have exclude {n : Nat} {e w d : Int} (cap : Busy.CapDoubles G n)
      (he : exc (J G) = e) (hw : Selection.width G = w) (hd : d ≤ debt G)
      (ok : Busy.Accepts n e w d) :=
    Busy.exclude cap f stop done h p src.pure root slopes he hw hd ok
  rcases bands with ⟨he,lb,ub⟩ | ⟨he,lb,ub⟩ | ⟨he,lb,ub⟩
  · by_cases hw : Selection.width G = 1362
    · exact (exclude nine he hw (by omega) b22_1362_9).elim
    by_cases ht : Selection.width G = 1390
    · exact (exclude (seven (by omega)) he ht (by omega) b22_1390_7).elim
    exact .inr (.inl ⟨he,by omega,by omega⟩)
  · by_cases hw : Selection.width G = 1368
    · exact (exclude nine he hw (by omega) b24_1368_9).elim
    by_cases ht : Selection.width G = 1384
    · exact (exclude (seven (by omega)) he ht (by omega) b24_1384_7).elim
    have widths : Selection.width G = 1372 ∨ Selection.width G = 1376 ∨ Selection.width G = 1380 := by omega
    have paid : debt G = 24 := by
      by_contra no
      rcases widths with t|t|t
      · exact exclude nine he t (by omega) b24_1372_9_1
      · by_cases next : 26 ≤ debt G
        · exact exclude eight he t next b24_1376_8_2
        exact exclude (seven (by omega)) he t (by omega) b24_1376_7_1
      by_cases next : 26 ≤ debt G
      · exact exclude nine he t next b24_1380_9_2
      exact exclude (seven (by omega)) he t (by omega) b24_1380_7_1
    have good := seven (by omega)
    refine .inr (.inr ⟨he,paid,widths,good,?_⟩)
    apply Classical.byContradiction
    intro no
    have six : Busy.CapDoubles G 6 := by
      intro x hx hz
      have := good x hx hz
      have ne : count (double35 G x) ≠ 7 := fun eq => no ⟨x,hx,hz,eq⟩
      omega
    rcases widths with t|t|t
    · exact exclude six he t (by omega) b24_1372_6
    · exact exclude six he t (by omega) b24_1376_6
    exact exclude six he t (by omega) b24_1380_6
  have widths : Selection.width G = 1374 ∨ Selection.width G = 1378 ∨ Selection.width G = 1382 := by omega
  rcases widths with hw|hw|hw
  · exact (exclude nine he hw (by omega) b26_1374_9).elim
  · exact (exclude (seven (by omega)) he hw (by omega) b26_1378_7).elim
  exact (exclude eight he hw (by omega) b26_1382_8).elim

end Erdos151.Order67.Master.Spend36
