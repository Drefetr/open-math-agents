import order67_lean.master.PureWideCheck38
import order67_lean.master.LateRange38

/-! Refine the internal bare ceiling until no width in the
congruence class of the given excess can remain. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 Lower33 LowerPrices Sloped Conflict37
open scoped Classical
variable {G : Host} {w b : Int}

def Fine (n m : Nat) (e w b : Int) : Prop :=
  ∀ {u lim target : Int}, Wide.Accepts n m e u e lim target → w = u → b ≤ 2*lim → b < 2*target

theorem fine (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G ≤ 39) (p : Exterior G)
    (span : ∀ Q, Witness G Q → order Q = supportSize G) :
    Fine (supportSize G) (Reduction.highCount G) (exc (J G)) (Selection.width G) (B G) := by
  have part : Initial34.Partition G := by
    intro x
    constructor
    · intro off
      change 6 ≤ Reduction.bareDegree G x
      rw [← p.pure x off]
      exact degree_ge f.free f.cap done _
    exact fun hv a => Nat.not_lt_of_ge (WitnessCore.active_low f.free f.cap a) hv
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have can := can_one span
  have rt : RootAt G 1 1 := rootAt l f p can (fun Q w => by have := span Q w; omega) (by decide)
  have sl := plain l f done p can
  have bill := Spend38.demand_bound f p done part src.pure
  intro u lim target cert hw cap
  exact Wide.exclude f stop done p src.pure h cap bill rt sl rfl hw (internal_le_debt f.free f.cap) cert

private theorem even_floor {c : Int} (even : b%2 = 0) (bound : b < 2*c) :
    b ≤ 2*(c-1) := by omega

set_option maxHeartbeats 2000000 in
theorem end38 (v : Feasible 29 38 26 w b) (t : Fine 29 38 26 w b)
    (r0 : Conflict.Accepts 29 38 26 52 0 1742 26 80 13)
    (r1 : Conflict.Accepts 29 38 26 52 0 1360 26 12 0)
    (r2 : Conflict.Accepts 29 38 26 52 1396 1742 26 12 0)
    (r3 : Wide.Accepts 29 38 26 1362 26 12 0)
    (r4 : Wide.Accepts 29 38 26 1366 26 12 0)
    (r5 : Wide.Accepts 29 38 26 1370 26 12 0)
    (r6 : Wide.Accepts 29 38 26 1374 26 12 0)
    (r7 : Wide.Accepts 29 38 26 1378 26 12 6)
    (r8 : Wide.Accepts 29 38 26 1378 26 3 0)
    (r9 : Wide.Accepts 29 38 26 1378 26 5 4)
    (r10 : Wide.Accepts 29 38 26 1382 26 12 8)
    (r11 : Wide.Accepts 29 38 26 1382 26 3 0)
    (r12 : Wide.Accepts 29 38 26 1382 26 7 4)
    (r13 : Wide.Accepts 29 38 26 1386 26 12 6)
    (r14 : Wide.Accepts 29 38 26 1386 26 5 0)
    (r15 : Wide.Accepts 29 38 26 1390 26 12 0)
    (r16 : Wide.Accepts 29 38 26 1394 26 12 0)
    : False := by
  have small := even_floor v.even (v.step r0 (Int.le_refl _) v.low v.high v.cap)
  have low : 1360 < w := by
    by_contra ne
    exact Int.not_lt_of_ge v.nonneg (v.step r1 (Int.le_refl _) v.low (by omega) (by omega))
  have high : w < 1396 := by
    by_contra ne
    exact Int.not_lt_of_ge v.nonneg (v.step r2 (Int.le_refl _) (by omega) v.high (by omega))
  have widths : w = 1362 ∨ w = 1366 ∨ w = 1370 ∨ w = 1374 ∨ w = 1378 ∨ w = 1382 ∨ w = 1386 ∨ w = 1390 ∨ w = 1394 := by
    have := v.residue
    omega
  rcases widths with hw | hw | hw | hw | hw | hw | hw | hw | hw
  · exact Int.not_lt_of_ge v.nonneg (t r3 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r4 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r5 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r6 hw small)
  · have c7 := even_floor v.even (t r7 hw small)
    have c9 := even_floor v.even (t r9 hw c7)
    exact Int.not_lt_of_ge v.nonneg (t r8 hw c9)
  · have c10 := even_floor v.even (t r10 hw small)
    have c12 := even_floor v.even (t r12 hw c10)
    exact Int.not_lt_of_ge v.nonneg (t r11 hw c12)
  · have c13 := even_floor v.even (t r13 hw small)
    exact Int.not_lt_of_ge v.nonneg (t r14 hw c13)
  · exact Int.not_lt_of_ge v.nonneg (t r15 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r16 hw small)

set_option maxHeartbeats 2000000 in
theorem end39 (v : Feasible 28 39 28 w b) (t : Fine 28 39 28 w b)
    (r0 : Conflict.Accepts 28 39 28 52 0 1742 28 80 11)
    (r1 : Conflict.Accepts 28 39 28 52 0 1360 28 12 0)
    (r2 : Conflict.Accepts 28 39 28 52 1396 1742 28 12 0)
    (r3 : Wide.Accepts 28 39 28 1364 28 10 0)
    (r4 : Wide.Accepts 28 39 28 1368 28 10 0)
    (r5 : Wide.Accepts 28 39 28 1372 28 10 0)
    (r6 : Wide.Accepts 28 39 28 1376 28 10 3)
    (r7 : Wide.Accepts 28 39 28 1376 28 2 0)
    (r8 : Wide.Accepts 28 39 28 1380 28 1 0)
    (r9 : Wide.Accepts 28 39 28 1380 28 10 6)
    (r10 : Wide.Accepts 28 39 28 1380 28 2 2)
    (r11 : Wide.Accepts 28 39 28 1380 28 3 3)
    (r12 : Wide.Accepts 28 39 28 1380 28 4 4)
    (r13 : Wide.Accepts 28 39 28 1380 28 5 5)
    (r14 : Wide.Accepts 28 39 28 1384 28 10 7)
    (r15 : Wide.Accepts 28 39 28 1384 28 3 0)
    (r16 : Wide.Accepts 28 39 28 1384 28 6 4)
    (r17 : Wide.Accepts 28 39 28 1388 28 10 4)
    (r18 : Wide.Accepts 28 39 28 1388 28 3 0)
    (r19 : Wide.Accepts 28 39 28 1392 28 10 0)
    : False := by
  have small := even_floor v.even (v.step r0 (Int.le_refl _) v.low v.high v.cap)
  have low : 1360 < w := by
    by_contra ne
    exact Int.not_lt_of_ge v.nonneg (v.step r1 (Int.le_refl _) v.low (by omega) (by omega))
  have high : w < 1396 := by
    by_contra ne
    exact Int.not_lt_of_ge v.nonneg (v.step r2 (Int.le_refl _) (by omega) v.high (by omega))
  have widths : w = 1364 ∨ w = 1368 ∨ w = 1372 ∨ w = 1376 ∨ w = 1380 ∨ w = 1384 ∨ w = 1388 ∨ w = 1392 := by
    have := v.residue
    omega
  rcases widths with hw | hw | hw | hw | hw | hw | hw | hw
  · exact Int.not_lt_of_ge v.nonneg (t r3 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r4 hw small)
  · exact Int.not_lt_of_ge v.nonneg (t r5 hw small)
  · have c6 := even_floor v.even (t r6 hw small)
    exact Int.not_lt_of_ge v.nonneg (t r7 hw c6)
  · have c9 := even_floor v.even (t r9 hw small)
    have c13 := even_floor v.even (t r13 hw c9)
    have c12 := even_floor v.even (t r12 hw c13)
    have c11 := even_floor v.even (t r11 hw c12)
    have c10 := even_floor v.even (t r10 hw c11)
    exact Int.not_lt_of_ge v.nonneg (t r8 hw c10)
  · have c14 := even_floor v.even (t r14 hw small)
    have c16 := even_floor v.even (t r16 hw c14)
    exact Int.not_lt_of_ge v.nonneg (t r15 hw c16)
  · have c17 := even_floor v.even (t r17 hw small)
    exact Int.not_lt_of_ge v.nonneg (t r18 hw c17)
  · exact Int.not_lt_of_ge v.nonneg (t r19 hw small)

end Erdos151.Order67.Master.Spend38
