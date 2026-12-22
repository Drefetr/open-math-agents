import order67_lean.master.PathCost22
import order67_lean.master.Relaxed28Path

/-! Control of a light vertex omitted by a failed path in a link.
A further heavy position on the path consumes one of the hits
available from light positions and neighbours of the omission. -/
namespace Erdos151.Order67.Master.Missed22
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition six_two from order67_lean.pathrank.Accounting
open private Relaxed28.light Relaxed28.tips from order67_lean.master.Relaxed28Path
variable {G Q H : Host} {u v x y z : V}

noncomputable def hits (Q : Host) (u : V) (P : Set67) :=
  count (fun i => P i ∧ degree Q i = 8) + count (fun i => P i ∧ Q.adj u i)

structure Bounds (Q : Host) (v u : V) (P : Set67) : Prop where
  root : degree Q v = 8
  alone : ∀ i, Q.adj v i → ¬ P i → degree Q i = 8 → i = u
  large : ∀ i, Q.adj v i → ¬ P i → Q.adj u i → 10 ≤ degree Q i
  total : 2 + count (fun i => P i ∧ 10 ≤ degree Q i) ≤ hits Q u P

private theorem path_hits (eight : MinEight Q) (p : PathCore Q H v x y z)
    (uo : omitted Q H u) (sz : count (omitted Q H) = 2)
    (sum : keptDegree Q H x + keptDegree Q H y + keptDegree Q H z ≤ 22) :
    2 + count (fun i => pathSet x y z i ∧ 10 ≤ degree Q i) ≤ hits Q u (pathSet x y z) := by
  let cost (i : V) := keep (degree Q i = 8) 1 + keep (Q.adj u i) 1 - keep (10 ≤ degree Q i) 1
  have low {i : V} (s : support H i) (vi : Q.adj v i) :
      8 ≤ (keptDegree Q H i : Int) + cost i := by
    have := eight i ⟨v,Q.symm vi⟩
    have := degree_partition Q H i
    rw [keptDegree,inside_degree s]
    by_cases adj : Q.adj u i
    · have b : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ e => e.1
      simp only [cost,keep,if_pos adj]
      split <;> split <;> omega
    have : into Q (omitted Q H) i < count (omitted Q H) :=
      count_lt (fun _ e => e.1) uo (fun e => adj (Q.symm e.2))
    simp only [cost,keep,if_neg adj]
    split <;> split <;> omega
  have := low ⟨_,p.xy⟩ p.path.vx
  have := low ⟨_,p.yz⟩ p.path.vy
  have := low ⟨_,H.symm p.yz⟩ p.path.vz
  have eq : (count (fun i => pathSet x y z i ∧ degree Q i = 8) : Int) +
      count (fun i => pathSet x y z i ∧ Q.adj u i) -
      count (fun i => pathSet x y z i ∧ 10 ≤ degree Q i) = cost x + cost y + cost z := by
    rw [← indicator,← indicator,← indicator,← total_add,← total_sub,← p.total_path cost]
    apply total_congr
    intro i
    by_cases h : pathSet x y z i <;> by_cases d : degree Q i = 8 <;>
      by_cases adj : Q.adj u i <;> by_cases big : 10 ≤ degree Q i <;> simp [cost,keep,h,d,adj,big]
  unfold hits
  omega

private theorem consequences (k : K4Free Q) (eight : MinEight Q) (p : PathCore Q H v x y z)
    (vu : Q.adj v u) (uo : omitted Q H u) (sz : count (omitted Q H) = 2)
    (h : omittedHeavy Q H = 0)
    (sum : keptDegree Q H x + keptDegree Q H y + keptDegree Q H z ≤ 22) :
    Bounds Q v u (pathSet x y z) := by
  have vo : omitted Q H v := ⟨⟨_,vu⟩,p.centre⟩
  have ne : v ≠ u := fun e => Q.loopless u (e ▸ vu)
  have retained (i : V) (vi : Q.adj v i) (iu : i ≠ u) : support H i := by
    apply Classical.byContradiction
    intro off
    have oi : omitted Q H i := ⟨⟨_,Q.symm vi⟩,off⟩
    let rest := fun j => omitted Q H j ∧ j ≠ i
    have lt : count rest < count (omitted Q H) :=
      count_lt (fun _ t => t.1) oi (fun t => t.2 rfl)
    have := two_vertices (S := rest) ⟨vo,fun e => Q.loopless i (e ▸ vi)⟩ ⟨uo,Ne.symm iu⟩ ne
    omega
  refine ⟨Relaxed28.light eight vo h,?_,?_,path_hits eight p uo sz sum⟩
  · intro i vi out di
    exact Classical.byContradiction fun iu => p.omitted k vi di out (retained i vi iu)
  intro i vi out ui
  have si := retained i vi (fun e => Q.loopless u (e ▸ ui))
  have lo := p.minimum k si out
  have upper := kept_mono p.subQ i
  rw [keptDegree,inside_degree si] at upper
  have two : 2 ≤ into Q (omitted Q H) i :=
    two_vertices ⟨vo,Q.symm vi⟩ ⟨uo,Q.symm ui⟩ ne
  have := degree_partition Q H i
  omega

private theorem edge22 (k : K4Free Q) (eight : MinEight Q) (p : PathCore Q H v x y z)
    (vu : Q.adj v u) (uo : omitted Q H u) (sz : count (omitted Q H) = 2)
    (hy : keptDegree Q H y = 6) : keptDegree Q H x ≠ 6 ∧ keptDegree Q H z ≠ 6 := by
  obtain ⟨_,sy⟩ := six_two eight ⟨_,p.yz⟩ sz hy
  constructor
  · intro hx
    obtain ⟨_,sx⟩ := six_two eight ⟨_,p.xy⟩ sz hx
    exact k v u x y vu p.path.vx p.path.vy ⟨sx u uo,p.path.xy,Q.symm (sy u uo)⟩
  intro hz
  obtain ⟨_,sz'⟩ := six_two eight ⟨_,H.symm p.yz⟩ sz hz
  exact k v u y z vu p.path.vy p.path.vz ⟨sy u uo,p.path.yz,Q.symm (sz' u uo)⟩

theorem missed (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 31)
    (hf : exc Q = 22) (bp : BadPath Q v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u)
    (drop : ∀ K, count (omitted Q K) = 9 ∨ count (omitted Q K) = 10 → 24 ≤ loss Q K) :
    Bounds Q v u (pathSet x y z) := by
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
  have sharp := rank22 p kq ext prices capH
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
    (fun eq hy => by
      have := edge22 kq eight p vu uo (by unfold r at eq; omega) (by dsimp [B] at hy; omega)
      dsimp [A,C]
      omega)
    (fun eq h hx hz => Relaxed28.tips eight diamond p vu du uo
      (by unfold r at eq; omega) (by omega) (by dsimp [A] at hx; omega) (by dsimp [C] at hz; omega))
    (fun eq h => by
      have size8 : count (omitted Q H) = 8 := by unfold r at eq; omega
      have le := light_edges (P := omitted Q H) diamond
        (fun _ hi => Relaxed28.light eight hi (by omega)) (by omega)
      rw [size8] at le
      unfold omittedEdges
      omega)
    (fun big => by
      unfold r at big
      by_cases el : count (omitted Q H) = 11
      · have bd : 24 ≤ removal Q (omitted Q H) := eleven24 f w cov (omitted Q H) (fun _ h => h.1) el
        rw [removal_loss] at bd
        exact bd
      exact drop H (by omega))
  dsimp only [r,A,B,C] at zcost
  exact consequences kq eight p vu uo (by omega) (by omega) (by omega)

end Erdos151.Order67.Master.Missed22
