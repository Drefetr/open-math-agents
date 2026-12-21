import order67_lean.master.Relaxed28Cost
import order67_lean.master.Light28

/-! The numerical bound applies to every failed path with a missed
light neighbour. The two light vertices dropped from the core force a
large sum of light positions and contacts along the path. -/
namespace Erdos151.Order67.Master.Relaxed28
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition six_two from order67_lean.pathrank.Accounting
variable {G Q H : Host} {u v x y z : V}

private theorem light (eight : MinEight Q) (vo : omitted Q H v)
    (h : omittedHeavy Q H = 0) : degree Q v = 8 := by
  have := eight v vo.1
  by_cases hi : 9 ≤ degree Q v
  · have t : count (fun j => j = v) ≤ omittedHeavy Q H :=
      count_mono (fun _ eq => eq.symm ▸ (show omitted Q H v ∧ 9 ≤ degree Q v from ⟨vo,hi⟩))
    rw [count_singleton] at t
    omega
  omega

private theorem tips (eight : MinEight Q) (diamond : LightDiamond Q)
    (p : PathCore Q H v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (uo : omitted Q H u) (sz : count (omitted Q H) = 3) (h : omittedHeavy Q H = 0)
    (hx : keptDegree Q H x = 5) (hz : keptDegree Q H z = 5) : False := by
  have dv := light eight (show omitted Q H v from ⟨⟨_,vu⟩,p.centre⟩) h
  have tip {i : V} (hi : support H i) (vi : Q.adj v i) (five : keptDegree Q H i = 5) :
      degree Q i = 8 ∧ Q.adj u i := by
    have := eight i ⟨v,Q.symm vi⟩
    have := degree_partition Q H i
    have hi' : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ e => e.1
    rw [keptDegree,inside_degree hi] at five
    refine ⟨by omega,?_⟩
    apply Classical.byContradiction
    intro no
    have : into Q (omitted Q H) i < count (omitted Q H) :=
      count_lt (fun _ e => e.1) uo (fun e => no (Q.symm e.2))
    omega
  obtain ⟨dx,ux⟩ := tip ⟨_,p.xy⟩ p.path.vx hx
  obtain ⟨dz,uz⟩ := tip ⟨_,H.symm p.yz⟩ p.path.vz hz
  exact p.path.ne (diamond v u x z dv du dx dz vu p.path.vx p.path.vz ux uz)

private theorem edge (k : K4Free Q) (eight : MinEight Q) (p : PathCore Q H v x y z)
    (vu : Q.adj v u) (uo : omitted Q H u) (sz : count (omitted Q H) = 2)
    (hx : keptDegree Q H x = 6) (hy : keptDegree Q H y = 6) : False := by
  obtain ⟨_,sx⟩ := six_two eight ⟨_,p.xy⟩ sz hx
  obtain ⟨_,sy⟩ := six_two eight ⟨_,p.yz⟩ sz hy
  exact k v u x y vu p.path.vx p.path.vy ⟨sx u uo,p.path.xy,Q.symm (sy u uo)⟩

def hits (Q : Host) (u : V) (P : Set67) : Prop :=
  3 ≤ count (fun i => P i ∧ degree Q i = 8) + count (fun i => P i ∧ Q.adj u i)

private theorem path_hits (eight : MinEight Q) (p : PathCore Q H v x y z)
    (uo : omitted Q H u) (sz : count (omitted Q H) = 2)
    (sum : keptDegree Q H x + keptDegree Q H y + keptDegree Q H z ≤ 21) :
    hits Q u (pathSet x y z) := by
  let cost (i : V) := keep (degree Q i = 8) 1 + keep (Q.adj u i) 1
  have low {i : V} (s : support H i) (vi : Q.adj v i) :
      8 ≤ (keptDegree Q H i : Int) + cost i := by
    have := eight i ⟨v,Q.symm vi⟩
    have := degree_partition Q H i
    rw [keptDegree,inside_degree s]
    by_cases adj : Q.adj u i
    · have b : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ e => e.1
      simp only [cost,keep,if_pos adj]
      split <;> omega
    have : into Q (omitted Q H) i < count (omitted Q H) :=
      count_lt (fun _ e => e.1) uo (fun e => adj (Q.symm e.2))
    simp only [cost,keep,if_neg adj]
    split <;> omega
  have := low ⟨_,p.xy⟩ p.path.vx
  have := low ⟨_,p.yz⟩ p.path.vy
  have := low ⟨_,H.symm p.yz⟩ p.path.vz
  have eq : (count (fun i => pathSet x y z i ∧ degree Q i = 8) : Int) +
      count (fun i => pathSet x y z i ∧ Q.adj u i) = cost x + cost y + cost z := by
    rw [← indicator,← indicator,← total_add,← p.total_path cost]
    apply total_congr
    intro i
    by_cases h : pathSet x y z i <;> simp [cost,keep,h]
  unfold hits
  omega

theorem missed (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (hf : exc Q = 20) (bp : BadPath Q v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) : degree Q v = 8 ∧ hits Q u (pathSet x y z) := by
  have k := f.free
  have cap := f.cap
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have kq := k.mono (w.1.trans (marked_sub G))
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq w.2).cover kq w.2.1
  have eight := minimum k w
  obtain ⟨H,p⟩ := bp.core w.2
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
  have vo : omitted Q H v := ⟨⟨_,vu⟩,p.centre⟩
  have uo : omitted Q H u := ⟨⟨_,Q.symm vu⟩,p.omitted kq vu du out⟩
  have two := two_omitted vo uo vu
  have size := omitted_size p.subQ
  obtain ⟨M,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission M ext.free ext.minimal).cover ext.free ext.minimal.1
  have prices : LowerDensity.PriceTests M :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten M ext.free ext.minimal⟩
  have capQ (i) := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) i) (degree_le k cap i)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have core := p.order19 kq tests
  have diamond := cov.diamond eight
  have outside := p.outside_size
  have bounds := p.path_bounds kq
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have lx := kept_bounds k cap w sx p.centre p.path.vx
  have ly := kept_bounds k cap w sy p.centre p.path.vy
  have lz := kept_bounds k cap w sz p.centre p.path.vz
  let r : Int := count (omitted Q H)
  let A : Position 1 r := ⟨degree H x, keptDegree Q H x, PathRank.gain (degree H x) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ x), lx.1, by omega, Int.le_refl _⟩
  let B : Position 2 r := ⟨degree H y, keptDegree Q H y, PathRank.gain (degree H y) 2,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ y), ly.1, by omega, Int.le_refl _⟩
  let C : Position 1 r := ⟨degree H z, keptDegree Q H z, PathRank.gain (degree H z) 1,
    by omega, Int.ofNat_le.mpr (kept_mono p.subQ z), lz.1, by omega, Int.le_refl _⟩
  have lossBound := p.loss_bound_path
  rw [hf] at lossBound
  have rank := extension_rank p kq ext prices capH
  have sharp := rank20 p (kq.mono p.subQ) ext prices capH
  have next : 20 ≤ order H := by
    by_cases small : order H ≤ 19
    · obtain ⟨i,si,_,win⟩ := path_window census tables.words crit small p.xy p.yz p.xz p.path.ne
      have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
      exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
    omega
  have zcost := cost A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := loss Q H) (by unfold r; omega) (by omega) (by unfold r; omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) lossBound rank sharp
    (fun eq h => pair20 kq eight diamond p vu du uo (by unfold r at eq; omega) (by omega))
    (fun eq => triple20 kq eight p vu uo (by unfold r at eq; omega))
    (fun eq hx hy => edge kq eight p vu uo (by unfold r at eq; omega)
      (by dsimp [A] at hx; omega) (by dsimp [B] at hy; omega))
    (fun eq h hx hz => tips eight diamond p vu du uo (by unfold r at eq; omega) (by omega)
      (by dsimp [A] at hx; omega) (by dsimp [C] at hz; omega))
  dsimp only [r,A,B,C] at zcost
  exact ⟨light eight vo (by omega),path_hits eight p uo (by omega) (by omega)⟩

end Erdos151.Order67.Master.Relaxed28
