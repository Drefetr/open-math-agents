import order67_lean.master.Cost128
import order67_lean.master.Triple128

/-! At most two vertices are omitted by any failed path at order 29,
excess at most 24. Thus at most one light neighbour may lie outside
the path, and its remaining off-path neighbours are large. -/
namespace Erdos151.Order67.Master.Path128
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition from order67_lean.pathrank.Accounting
variable {G Q H : Host} {i u v x y z : V}

theorem short (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (p : PathCore Q H v x y z) : count (omitted Q H) ≤ 2 := by
  have k := f.free
  have cap := f.cap
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have kq := k.mono (w.1.trans (marked_sub G))
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq w.2).cover kq w.2.1
  have eight := minimum k w
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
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
  have rank := extension_rank p kq ext prices capH
  obtain ⟨sharp,_⟩ := Fee30.rank30 p kq ext prices capH
  have next : 20 ≤ order H := by
    by_cases small : order H ≤ 19
    · obtain ⟨i,si,_,win⟩ := path_window census tables.words crit small p.xy p.yz p.xz p.path.ne
      have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
      exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
    omega
  have loss : 24-loss Q H ≥ outsideExcess H (pathSet x y z) +
      (A.K-8) + (B.K-8) + (C.K-8) := by
    dsimp only [A,B,C,outsideExcess]
    omega
  have zcost := cost A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := PathRank.loss Q H) (by unfold r; omega) (by omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) loss rank sharp
    (fun big => by
      have t := drop kq eight cov (H := H) (by unfold r at big; omega) (by omega)
      unfold r
      split <;> split at t <;> omega)
    (fun eq => by
      have three : count (omitted Q H) = 3 := by unfold r at eq; omega
      exact ⟨by simpa [Trip,A] using triple kq eight diamond three sx ⟨_,p.path.xy⟩,
        by simpa [Trip,B] using triple kq eight diamond three sy ⟨_,p.path.yz⟩,
        by simpa [Trip,C] using triple kq eight diamond three sz ⟨_,Q.symm p.path.yz⟩,
        adjacent kq eight three sx sy p.path.xy⟩)
  unfold r at zcost
  omega

private theorem retained (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (p : PathCore Q H v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (vi : Q.adj v i) (iu : i ≠ u) : support H i := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have vo : omitted Q H v := ⟨⟨_,vu⟩,p.centre⟩
  have uo : omitted Q H u := ⟨⟨_,Q.symm vu⟩,p.omitted k vu du out⟩
  have ne : v ≠ u := fun h => Q.loopless u (h ▸ vu)
  have sz := short a f w n e p
  apply Classical.byContradiction
  intro off
  have oi : omitted Q H i := ⟨⟨_,Q.symm vi⟩,off⟩
  let rest := fun j => omitted Q H j ∧ j ≠ i
  have lt : count rest < count (omitted Q H) :=
    count_lt (fun _ t => t.1) oi (fun t => t.2 rfl)
  have := two_vertices (S := rest) ⟨vo,fun h => Q.loopless i (h ▸ vi)⟩ ⟨uo,Ne.symm iu⟩ ne
  omega

theorem lone (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (bp : BadPath Q v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (vi : Q.adj v i) (off : ¬ pathSet x y z i)
    (di : degree Q i = 8) : i = u := by
  obtain ⟨H,p⟩ := bp.core w.2
  have k := f.free.mono (w.1.trans (marked_sub G))
  exact Classical.byContradiction fun iu =>
    p.omitted k vi di off (retained a f w n e p vu du out vi iu)

theorem large (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 29)
    (e : exc Q ≤ 24) (bp : BadPath Q v x y z) (vu : Q.adj v u) (du : degree Q u = 8)
    (out : ¬ pathSet x y z u) (vi : Q.adj v i) (off : ¬ pathSet x y z i)
    (ui : Q.adj u i) : 10 ≤ degree Q i := by
  obtain ⟨H,p⟩ := bp.core w.2
  have k := f.free.mono (w.1.trans (marked_sub G))
  have vo : omitted Q H v := ⟨⟨_,vu⟩,p.centre⟩
  have uo : omitted Q H u := ⟨⟨_,Q.symm vu⟩,p.omitted k vu du out⟩
  have ne : v ≠ u := fun h => Q.loopless u (h ▸ vu)
  have si := retained a f w n e p vu du out vi (fun h => Q.loopless u (h ▸ ui))
  have lo := p.minimum k si off
  have upper := kept_mono p.subQ i
  rw [keptDegree,inside_degree si] at upper
  have two : 2 ≤ into Q (omitted Q H) i :=
    two_vertices ⟨vo,Q.symm vi⟩ ⟨uo,Q.symm ui⟩ ne
  have := degree_partition Q H i
  omega

end Erdos151.Order67.Master.Path128
