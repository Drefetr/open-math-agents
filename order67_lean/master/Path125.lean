import order67_lean.master.Slim124
import order67_lean.master.PathGeom125

/-! A failed path in a minimal witness on 28 vertices with at most
125 edges omits at most three vertices. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
variable {Q H : Host} {v x y z : V}

set_option maxHeartbeats 500000 in
theorem short (a : Local) (kq : K4Free Q) (m : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 125) (top : ∀ i, degree Q i ≤ 12) (p : PathCore Q H v x y z) :
    count (omitted Q H) ≤ 3 := by
  have e : exc Q ≤ 26 := by unfold exc; rw [twice_edges]; omega
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq m).cover kq m.1
  have eight : MinEight Q := fun _ h => WitnessCore.minimum_degree kq m h
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
  have size := omitted_size p.subQ
  obtain ⟨F,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission F ext.free ext.minimal).cover ext.free ext.minimal.1
  have prices : LowerDensity.PriceTests F :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten F ext.free ext.minimal⟩
  have capQ (i) : degree Q i ≤ 13 := Nat.le_trans (top i) (by decide)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have core := p.order19 kq tests
  have outside := p.outside_size
  have bounds := p.path_bounds kq
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have lx := kept eight top sx ⟨_,Q.symm p.path.vx⟩
  have ly := kept eight top sy ⟨_,Q.symm p.path.vy⟩
  have lz := kept eight top sz ⟨_,Q.symm p.path.vz⟩
  let r : Int := count (omitted Q H)
  let A : Position 1 r := ⟨degree H x, keptDegree Q H x, PathRank.gain (degree H x) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ x), lx.1, by omega, Int.le_refl _⟩
  let B : Position 2 r := ⟨degree H y, keptDegree Q H y, PathRank.gain (degree H y) 2,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ y), ly.1, by omega, Int.le_refl _⟩
  let C : Position 1 r := ⟨degree H z, keptDegree Q H z, PathRank.gain (degree H z) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ z), lz.1, by omega, Int.le_refl _⟩
  have lossBound := p.loss_bound_path
  have rank := extension_rank p kq ext prices capH
  obtain ⟨sharp,_⟩ := Fee30.rank30 p kq ext prices capH
  have next : 20 ≤ order H := by
    by_cases small : order H ≤ 19
    · obtain ⟨i,si,_,win⟩ := path_window census tables.words crit small p.xy p.yz p.xz p.path.ne
      have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
      exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
    omega
  have loss : 26-loss Q H ≥ outsideExcess H (pathSet x y z) +
      (A.K-8) + (B.K-8) + (C.K-8) := by
    dsimp only [A,B,C,outsideExcess]
    omega
  have zcost := cost125 A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (Δ := PathRank.loss Q H)
    (by unfold r; omega) (by omega) loss rank sharp
    (fun four => at_four kq eight cov p (by unfold r at four; omega))
    (fun five => at_five kq eight cov p (by unfold r at five; omega))
    (fun many => at_many kq eight cov (by unfold r at many; omega) (by omega))
  unfold r at zcost
  omega

end Erdos151.Order67.Master.Path125
#print axioms Erdos151.Order67.Master.Path125.short
