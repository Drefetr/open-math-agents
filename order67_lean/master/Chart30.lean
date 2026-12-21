import order67_lean.master.PathCost30
import order67_lean.master.Chart31

/-! For an adjacent pair of omissions at order thirty, the two fee
lines still force the sum of the induced path degrees down to 22.
If three omitted vertices span a triangle, no path vertex sees all
three. This excludes the possible induced five at the middle. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private degree_partition partition_mantel from order67_lean.pathrank.Accounting
open private Missed22.edge22 Missed22.consequences from order67_lean.master.PathMiss22
open private Missed22.chart from order67_lean.master.Chart31
open private Relaxed28.light from order67_lean.master.Relaxed28Path
variable {G Q H : Host} {u v x y z : V}

namespace Missed22

private theorem six30 {i : V} (k : K4Free Q) (eight : MinEight Q) (h : support H i)
    (s : support Q i) (sz : count (omitted Q H) = 3) (eq : omittedEdges Q H = 3) :
    6 ≤ (keptDegree Q H i : Int) := by
  have := eight i s
  have := degree_partition Q H i
  rw [keptDegree,inside_degree h]
  apply Int.le_of_not_gt
  intro small
  have all (j) (u : omitted Q H j) : Q.adj i j := by
    apply Classical.byContradiction
    intro no
    have : into Q (omitted Q H) i < count (omitted Q H) :=
      count_lt (fun _ e => e.1) u (fun e => no e.2)
    omega
  have bd := partition_mantel k all
  rw [mass_eq,sz] at bd
  unfold omittedEdges at eq
  omega

theorem missed30 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 30)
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
  obtain ⟨sharp,other⟩ := Fee30.rank30 p kq ext prices capH
  have next : 20 ≤ order H := by
    by_cases small : order H ≤ 19
    · obtain ⟨i,si,_,win⟩ := path_window census tables.words crit small p.xy p.yz p.xz p.path.ne
      have di : 9 ≤ degree H i := by unfold PivotWindow at win; omega
      exact (p.fails (tests.nine (by omega) i si.1 si.2 di)).elim
    omega
  have zcost := Fee30.cost30 A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := loss Q H) (by unfold r; omega) (by omega) (by unfold r; omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) lossBound rank sharp other
    (fun eq h => pair20 kq eight diamond p vu du uo (by unfold r at eq; omega) (by omega))
    (fun eq m => by
      have sz3 : count (omitted Q H) = 3 := by unfold r at eq; omega
      exact ⟨six30 kq eight sx ⟨_,p.subQ p.xy⟩ sz3 m,
        six30 kq eight sy ⟨_,p.subQ p.yz⟩ sz3 m,
        six30 kq eight sz ⟨_,p.subQ (H.symm p.yz)⟩ sz3 m⟩)
    (fun eq hy => by
      have := Missed22.edge22 kq eight p vu uo (by unfold r at eq; omega) (by dsimp [B] at hy; omega)
      dsimp [A,C]
      omega)
    (fun eq h => by
      have size8 : count (omitted Q H) = 8 := by unfold r at eq; omega
      have le := light_edges (P := omitted Q H) diamond
        (fun _ hi => Relaxed28.light eight hi (by omega)) (by omega)
      rw [size8] at le
      unfold omittedEdges
      omega)
    (fun big => drop H (by unfold r at big; omega))
  dsimp only [r,A,B,C] at zcost
  exact Missed22.consequences kq eight p vu uo (by omega) (by omega) (by omega)

end Missed22

theorem accept30_22 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 30) (e : exc Q = 22) :
    ∀ v, support Q v → degree Q v ≤ 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have cov := ((a.paths.words _ k w.2).admission path_census k w.2).cover k w.2.1
  have lo := minimum f.free w
  intro v _ _ g hg m hm c fc
  refine Missed22.chart lo ?_ hg hm c fc
  intro x y z u bp vu du out
  exact Missed22.missed30 a f w n e bp vu du out (fun _ h => nineTen24 k lo cov h)

end Erdos151.Order67.Master
#print axioms Erdos151.Order67.Master.accept30_22
