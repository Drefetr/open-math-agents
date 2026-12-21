import order67_lean.master.PathTest125
import order67_lean.master.Path125

/-! Each score bounds the net path contribution at every larger
induced degree and every feasible actual degree. -/
namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank
open scoped Classical

private def actual (mid : Bool) (k : Nat) : Int :=
  if mid then Fee30.middle 176 k else end20 k

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3500000 in
private theorem checked_cost : ∀ mid : Bool, ∀ k K : Fin 13,
    (if mid then 4 else 5 : Nat) ≤ k.val → k.val ≤ K.val → 5 ≤ K.val →
    actual mid k.val + 1524*(8-(K.val : Int)) ≤ score125 mid K.val := by
  decide +kernel

set_option maxRecDepth 2048 in
set_option maxHeartbeats 3500000 in
private theorem checked_mono : ∀ mid : Bool, ∀ v K : Fin 13,
    v.val ≤ K.val → score125 mid K.val ≤ score125 mid v.val := by
  decide +kernel

theorem score_mono (mid : Bool) {v K : Nat} (le : v ≤ K) (hi : K ≤ 12) :
    score125 mid K ≤ score125 mid v :=
  checked_mono mid ⟨v,by omega⟩ ⟨K,by omega⟩ le

private theorem cost (mid : Bool) {k K : Nat} (lo : (if mid then 4 else 5 : Nat) ≤ k)
    (le : k ≤ K) (base : 5 ≤ K) (hi : K ≤ 12) :
    actual mid k + 1524*(8-(K : Int)) ≤ score125 mid K :=
  checked_cost mid ⟨k,by omega⟩ ⟨K,by omega⟩ lo le base

variable {Q H : Host} {v x y z : V}

theorem score_bound (a : Local) (kq : K4Free Q) (m : Minimal Q) (n : order Q = 28)
    (M : edges Q ≤ 125) (top : ∀ i, degree Q i ≤ 12) (p : PathCore Q H v x y z)
    (r : count (omitted Q H) = 3) :
    17032 + 1524*(loss Q H - 26) ≤
      score125 false (keptDegree Q H x) + score125 true (keptDegree Q H y) +
        score125 false (keptDegree Q H z) := by
  have e : exc Q ≤ 26 := by unfold exc; rw [twice_edges]; omega
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have admission (M : Host) (km : K4Free M) (m : Minimal M) :=
    (a.paths.words M km m).admission path_census km m
  have eight : MinEight Q := fun _ h => WitnessCore.minimum_degree kq m h
  have size := omitted_size p.subQ
  obtain ⟨F,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission F ext.free ext.minimal).cover ext.free ext.minimal.1
  have prices : LowerDensity.PriceTests F :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten F ext.free ext.minimal⟩
  have capQ (i) : degree Q i ≤ 13 := Nat.le_trans (top i) (by decide)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have outside := p.outside_size
  obtain ⟨dx,dy,dz⟩ := p.path_bounds kq
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have lx := Path125.kept eight top sx ⟨_,Q.symm p.path.vx⟩
  have ly := Path125.kept eight top sy ⟨_,Q.symm p.path.vy⟩
  have lz := Path125.kept eight top sz ⟨_,Q.symm p.path.vz⟩
  have ax := cost false dx (kept_mono p.subQ x) (by omega) lx.2
  have ay := cost true dy (kept_mono p.subQ y) (by omega) ly.2
  have az := cost false dz (kept_mono p.subQ z) (by omega) lz.2
  simp only [actual,Bool.false_eq_true,if_false,if_true] at ax ay az
  have lossBound := p.loss_bound_path
  have sharp := (Fee30.rank30 p kq ext prices capH).1
  unfold outsideExcess at sharp
  omega

end Erdos151.Order67.Master.Price125
