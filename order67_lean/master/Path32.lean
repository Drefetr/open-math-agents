import order67_lean.master.SharpDrop
import order67_lean.master.TwelveDrop
import order67_lean.master.Local

/-! A failure at order 32 with excess at most 20 would have to
satisfy the prescribed-path rank inequality at every small centre. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 PathRank
open private assembled from order67_lean.master.PathShort
open scoped Classical
variable {G Q : Host}

open LowerDensity in
private theorem two_big32 (k : K4Free G) (cap : Cap G)
    (w : Witness G Q) (n : order Q = 32) (hi : exc Q ≤ 20)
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

theorem path32 (a : Local) (k : K4Free G) (cap : Cap G)
    (w : Witness G Q) (n : order Q = 32) (hi : exc Q ≤ 20)
    (drop : ∀ T, (∀ i, T i → support Q i) → count T = 11 → 24 ≤ removal Q T) :
    False := by
  have tables := a.paths
  have census := path_census
  have ten (M : Host) (km : K4Free M) (m : Minimal M) := (a.density.tests km m).2
  have bad : 102 * exc Q < 64 * (order Q : Int) := by omega
  have kq := k.mono (w.1.trans (marked_sub G))
  have admission (M : Host) (km : K4Free M) (m : Minimal M) := (tables.words M km m).admission census km m
  have cov := (admission Q kq w.2).cover kq w.2.1
  have eight := minimum k w
  refine (Int.not_lt_of_ge (PathRank.endpoints eight cov ?_)) bad
  intro v d x y z bp u vu du
  apply Classical.byContradiction
  intro out
  obtain ⟨H,p⟩ := bp.core w.2
  have crit := p.critical kq
  have tests := p.of_nine_positions kq ((tables.pivots H x y z p.xy p.yz p.xz p.path.ne crit).test crit)
  have two := two_omitted (Q := Q) (H := H) ⟨⟨_,vu⟩,p.centre⟩
    ⟨⟨_,Q.symm vu⟩,p.omitted kq vu du out⟩ vu
  have size := omitted_size p.subQ
  obtain ⟨M,ext⟩ := extend_path p (kq.mono p.subQ) (by omega)
  have cm := (admission M ext.free ext.minimal).cover ext.free ext.minimal.1
  have di := extended_diamond ext cm
  have prices : LowerDensity.PriceTests M :=
    ⟨cm.nine (fun _ h => WitnessCore.minimum_degree ext.free ext.minimal h), ten M ext.free ext.minimal⟩
  have capQ (i) := Nat.le_trans (degree_mono (w.1.trans (marked_sub G)) i) (degree_le k cap i)
  have pivot (_n : 29 ≤ order Q) := p.order20 kq capQ tests (two_big32 k cap w n hi ⟨cov.nine eight,ten Q kq w.2⟩) di
  have diamond := cov.diamond eight
  let D := assembled k cap w p vu du out (p.order19 kq tests) pivot diamond ext prices
  have sharp := extension_sharp p kq ext prices (fun i =>
    Nat.le_trans (degree_mono p.subQ i) (capQ i))
  refine sharp_drop32 D (by omega) hi sharp rfl rfl rfl ?_ ?_ ?_
  · intro b
    change (count (omitted Q H) : Int) = 10 at b
    exact ten_drop22 (H := H) kq eight cov (by omega)
  · intro b
    change (count (omitted Q H) : Int) = 11 at b
    have u := drop (omitted Q H) (fun _ h => h.1) (by omega)
    rw [removal_loss] at u
    exact Int.le_trans (by decide : (22 : Int) ≤ 24) u
  · intro b
    change (count (omitted Q H) : Int) = 12 at b
    have tv : omitted Q H v := ⟨⟨_,vu⟩,p.centre⟩
    have sz := (ComparisonFloors.erase_identity tv Q).1
    have u := drop (ComparisonFloors.without (omitted Q H) v) (fun _ h => h.1.1) (by omega)
    have := centre_drop p
    change 22 ≤ loss Q H
    omega

end Erdos151.Order67.Master
