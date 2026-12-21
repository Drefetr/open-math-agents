import order67_lean.master.PathOmit20
import order67_lean.master.PathGeometry20
import order67_lean.master.Eleven24

/-! At excess 20, a failed two-edge prescription covers every light
neighbour of its root in orders 29 through 31. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open scoped Classical
variable {G Q : Host}

open LowerDensity in
private theorem two_big20 (k : K4Free G) (cap : Cap G)
    (w : Witness G Q) (n : 30 ≤ order Q) (hi : exc Q ≤ 20)
    (tests : PriceTests Q) : count (fun i => degree Q i = 13) ≤ 2 := by
  have sub := w.1.trans (marked_sub G)
  have top i := Nat.le_trans (degree_mono sub i) (degree_le k cap i)
  have budget := slackBound w.2
  have le : 2596 * (count (fun i => degree Q i = 13) : Int) ≤
      Exterior41.total (slack Q) := by
    rw [← indicator,← total_mul]
    apply total_le
    intro i
    by_cases h : degree Q i = 13
    · have supp : support Q i := WitnessCore.support_iff_degree_pos.mpr (by omega)
      have bound : LowerDensity.score Q i ≤ 484 * (degree Q i : Int) := spoke_bound (k.mono sub) w.2 top supp
      simp only [slack,weight,keep,if_pos h,if_pos supp]
      omega
    simp only [keep,if_neg h,Int.mul_zero]
    exact (localSlack k cap w tests i).1
  omega

theorem light20 (a : Local) (f : Facts G) (w : Witness G Q) (low : 29 ≤ order Q)
    (high : order Q ≤ 31) (hf : exc Q = 20) : PathRank.LightCovered Q := by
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
  have di := extended_diamond ext cm
  have prices : LowerDensity.PriceTests M :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten M ext.free ext.minimal⟩
  have capQ (i) := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) i) (degree_le k cap i)
  have capH (i) := Nat.le_trans (degree_mono p.subQ i) (capQ i)
  have pivot (n : 30 ≤ order Q) :=
    p.order20 kq capQ tests (two_big20 k cap w n (by omega) ⟨cov.nine eight,ten Q kq w.2⟩) di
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
  have drop (T : Set67) (sub : ∀ i, T i → support Q i) (n : count T = 11) :
      24 ≤ removal Q T := eleven24 f w cov T sub n
  refine drop20 A B C (W := count (outsideSet H (pathSet x y z)))
    (L := outsideExcess H (pathSet x y z)) (h := omittedHeavy Q H) (m := omittedEdges Q H)
    (Δ := loss Q H) (by unfold r; omega) (by omega) (by unfold r; omega)
    (by omega) (omitted_internal eight H) (omitted_turan kq H) lossBound
    (extension_rank p kq ext prices capH) (rank20 p (kq.mono p.subQ) ext prices capH)
    ?_ ?_ (omitted_light eight diamond) ?_ ?_
  · intro n h
    exact pair20 kq eight diamond p vu du uo (by unfold r at n; omega) (by omega)
  · intro n
    exact triple20 kq eight p vu uo (by unfold r at n; omega)
  · intro n
    have eq : count (omitted Q H) = 10 := by unfold r at n; omega
    exact ⟨ten_drop22 kq eight cov eq,add_middle20 p eq drop⟩
  · intro n
    have d := drop (omitted Q H) (fun _ h => h.1) (by unfold r at n; omega)
    rw [removal_loss] at d
    exact d

end Erdos151.Order67.Master
