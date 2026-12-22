import order67_lean.master.Light20
import order67_lean.master.Exclude20

/-! At order 28, excess 18 pays for one additional unit of outside
excess and one additional outside position in the excess-twenty
omission test. The degree ceiling then follows from the same margin. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
open private PriceSmall.point from order67_lean.master.Exclude20
variable {G Q : Host}

theorem light28 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (hf : exc Q = 18) : PathRank.LightCovered Q := by
  have k := f.free
  have cap := f.cap
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have kq := k.mono (w.1.trans (marked_sub G))
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq w.2).cover kq w.2.1
  have eight := minimum k w
  intro v _ x y z bp u vu du
  apply Classical.byContradiction
  intro out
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
  refine drop20 A B C (W := (count (outsideSet H (pathSet x y z)) : Int) + 1)
    (L := outsideExcess H (pathSet x y z) + 1) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := loss Q H) (by unfold r; omega) (by omega) (by unfold r; omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) ?_ ?_ ?_
    ?_ ?_ (omitted_light eight diamond) (by unfold r; omega) (by unfold r; omega)
  · dsimp [A,B,C]
    unfold outsideExcess
    omega
  · dsimp [A,B,C]
    omega
  · dsimp [A,B,C]
    omega
  · intro two' h
    exact pair20 kq eight diamond p vu du uo (by unfold r at two'; omega) (by omega)
  · intro three
    exact triple20 kq eight p vu uo (by unfold r at three; omega)

theorem ten28 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q = 18) : ∀ v, degree Q v ≤ 10 := by
  have p := Price20.point a f w (light28 a f w n e)
  have nn (v : V) : 0 ≤ Price20.margin Q v := by have := p v; split at this <;> omega
  have b := Price20.budget w.2
  intro v
  have := LowerDensity.pointBound nn v
  have := p v
  split at this <;> omega

theorem exclude18at28 (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q = 18)
    (nine : ∀ v, degree Q v = 9 → ∀ g ∈ book, ∀ m ∈ g.masks, ∀ c : Chart Q v g m,
      Forces c → g.accept m = true → PriceSmall.bad 31 g m = true → False) :
    False := by
  have h : ∀ g m, PriceSmall.bad (order Q) g m = PriceSmall.bad 31 g m := by
    intro g m
    rw [n]
    rfl
  have bound := total_le (PriceSmall.point a f w (light28 a f w n e) (ten28 a f w n e)
    (fun v dv g hg m hm c fc ac bad => nine v dv g hg m hm c fc ac ((h g m) ▸ bad)))
  rw [total_keep,total_add,total_mul,sum_weight,PriceSmall.balance] at bound
  change (order Q : Int) * 72 ≤ PriceSmall.rate (order Q) * exc Q + 0 at bound
  rw [e,n] at bound
  exact (by decide : ¬ ((28 : Int)*72 ≤ PriceSmall.rate 28 * 18 + 0)) bound

end Erdos151.Order67.Master
