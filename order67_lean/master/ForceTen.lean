import order67_lean.master.SmallScreenDiamond
import order67_lean.master.ForceChoice

/-! A ten-vertex loss can occur only at active size 37. The light diamond
exclusion rules out a tight Turán configuration with too few heavy
vertices. The chosen vertex's own contribution is retained separately. -/
namespace Erdos151.Order67.Master.ForceWalk
open Reduction Exterior41 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x : V}

private theorem live_diamond (k : K4Free G) (P : Set67) :
    PathRank.LightDiamond (inherited G (live G P)) := by
  let Q := inherited G (live G P)
  intro w i j t dw di dj dt wi wj wt ij it
  obtain ⟨R,u,sub,sw⟩ := wi.2.1
  have inc : Sub R Q := WitnessCore.sub_inherited_iff.mpr
    ⟨u.1,WitnessCore.supported_live u sub⟩
  have all {a b : V} (s : support R a) (da : degree Q a = 8) (e : Q.adj a b) : R.adj a b := by
    apply Classical.byContradiction
    intro no
    have lt : degree R a < degree Q a := count_lt (fun _ h => inc h) e no
    have := minimum k u a s
    omega
  have full {a : V} (s : support R a) (da : degree Q a = 8) : degree R a = 8 :=
    Nat.le_antisymm (Nat.le_trans (degree_mono inc a) (Nat.le_of_eq da)) (minimum k u a s)
  have ri := all sw dw wi
  have rj := all sw dw wj
  have rt := all sw dw wt
  have si : support R i := ⟨w,R.symm ri⟩
  have free := k.mono (u.1.trans (marked_sub G))
  have test := small_diamond free u.2 _ _ ri (full sw dw) (full si di)
  exact Exterior41.one test ⟨rj,all si di ij,full ⟨w,R.symm rj⟩ dj⟩
    ⟨rt,all si di it,full ⟨w,R.symm rt⟩ dt⟩

private theorem ten_bound {Q H : Host} (k : K4Free Q) (eight : MinEight Q)
    (diamond : PathRank.LightDiamond Q) (ten : count (PathRank.omitted Q H) = 10) :
    PathRank.omittedEdges Q H ≤ 31 ∨
      PathRank.omittedEdges Q H ≤ 30 + (PathRank.omittedHeavy Q H : Int) := by
  by_cases h : (PathRank.omittedHeavy Q H : Int) ≤ 1
  · left
    obtain ⟨b,ub,bd⟩ := PathRank.omitted_light eight diamond (by omega) h
    rcases (show PathRank.omittedHeavy Q H = 0 ∨ PathRank.omittedHeavy Q H = 1 by omega) with e|e
      <;> rw [ten,e] at ub bd <;> omega
  right
  by_cases two : (PathRank.omittedHeavy Q H : Int) = 2
  · have := PathRank.omitted_ten k eight diamond (by omega) two
    omega
  have turan := PathRank.omitted_turan k H
  rw [ten] at turan
  omega

theorem force_ten (k : K4Free G) (hx : live G P x) (ten : count (discarded G P x) = 10) :
    energy G (erase P x) ≤ energy G P - 18 - 2 * extra G P x := by
  let Q := inherited G (live G P)
  let H := inherited G (live G (erase P x))
  have supp (A : Set67) (v : V) : support (inherited G (live G A)) v ↔ live G A v := by
    refine ⟨fun ⟨_,h⟩ => h.2.1,fun h => ?_⟩
    exact WitnessCore.support_iff_degree_pos.mpr
      (Nat.lt_of_lt_of_le (by decide : 0 < 8) (WitnessCore.live_degree k h))
  have om : PathRank.omitted Q H = discarded G P x := by
    funext v
    simp [PathRank.omitted,Q,H,discarded,supp]
  have gc : cut Q (discarded G P x) = cut (marked G) (discarded G P x) :=
    Graph.ext (fun _ _ h => ⟨h.1.1,h.2⟩)
      (fun _ _ h => ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2⟩)
  have free : K4Free Q := k.mono ((cut_sub ..).trans (marked_sub G))
  have minQ : MinEight Q := fun _ h => WitnessCore.live_degree k ((supp _ _).mp h)
  have b := ten_bound (H := H) free minQ (live_diamond k P) (om ▸ ten)
  unfold PathRank.omittedEdges at b
  rw [om,gc] at b
  have q := discarded_extra k hx
  have add : (PathRank.omittedHeavy Q H : Int) + extra G P x ≤
      Exterior41.total (fun v => keep (discarded G P x v) (extra G P v)) + 1 := by
    unfold PathRank.omittedHeavy
    rw [om,← indicator]
    have z (a : Int) : Exterior41.total (fun v => keep (v = x) a) = a := by
      rw [total_keep,count_singleton,Int.natCast_one,Int.one_mul]
    conv_rhs => rw [← z 1,← total_add]
    conv_lhs => rw [← z (extra G P x),← total_add]
    apply Exterior41.total_le
    intro v
    by_cases a : v = x
    · subst v
      simp only [keep,discarded_self hx,if_true,true_and]
      split <;> omega
    by_cases m : discarded G P x v
    · have size : degree Q v = into (marked G) (live G P) v := inside_degree m.1
      have lo : 8 ≤ degree Q v := WitnessCore.live_degree k m.1
      simp only [keep,a,m,extra,if_true,if_false,true_and]
      split <;> omega
    simp [keep,a,m]
  have drop := energy_drop_exact k P x
  rw [ten,PathRank.mass_eq] at drop
  omega

end Erdos151.Order67.Master.ForceWalk
