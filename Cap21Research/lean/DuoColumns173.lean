import NestedTest
import DuoFit173
namespace Erdos151.Cap21.Nested.Duo
open Erdos151.PriceCheck Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand Word
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Cap21.Paired (Line feeVec validLine)
set_option maxHeartbeats 3000000

open Reach (off Direction width cost gap price adjust lineBound drop links minVec)

open Priority (slice stay selected stayVec pickVec height)

def liveTest (p : Permit) (d : Inputs) (a : Offer) (m : ℤ) (v : Live) :=
  let gain := onBonus d a
  let pre := height.sub (V.const _ m)
  let final := (V.const _ m).sub height
  pass d p a.window ((V.const _ v.stay).sub (((stayVec d a.dir m).add gain).add (minVec d a.dir.head a.dir.more))) &&
  pass d p a.window (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true true).add gain))) &&
  pass d p a.window (pre.gate ((V.const _ v.pre).sub ((pickVec d a.dir m true false).add gain))) &&
  pass d p a.window (pre.gate (final.gate ((V.const _ v.last).sub ((pickVec d a.dir m false false).add gain |>.add (lastBonus a)))))

theorem liveTest_ok {p : Permit} {d : Inputs} {a : Offer} {m : ℤ} {v : Live} (h : liveTest p d a m v)
    (x : CutRow) (valid : ValidRow x) (on : x.live = true) (ok : a.window.allows x) (e B : ℤ) (he : 0 ≤ e)
    (hx : e ≤ x.excess) (lh : x.h ≤ B) (ub : B ≤ x.b) :
    stay a.dir m x B + bonus a x + Reach.cost a.dir x B ≤ v.stay ∧
    (m ≤ 2*e+B → ∀ bad, selected a.dir m x true bad e B + bonus a x - a.dir.toDirection.fee x ≤ v.pre) ∧
    (2*e+B = m → selected a.dir m x false false e B + bonus a x + endGain a x - a.dir.toDirection.fee x ≤ v.last) := by
  obtain ⟨i,hi,eq⟩ := member (t:=(e,B)) valid on (in_labels he hx lh ub)
  simp only [liveTest,Bool.and_eq_true] at h
  have s := pass_ok h.1.1.1 hi eq on ok
  have p := pass_ok h.1.1.2 hi eq on ok
  have q := pass_ok h.1.2 hi eq on ok
  have l := pass_ok h.2 hi eq on ok
  have same (j : Slice) : slice j m x false false e B = slice j m x false false 0 B := by simp [slice]
  simp only [eq,sub_nonneg,same,portion_eq on] at s p q l
  push_cast at p q l
  simp only [stay,selected,bonus,flag21,Bid.host,hostBase,on,if_true,mul_zero,add_zero,Bool.false_eq_true,if_false,Bool.true_eq_false,false_and,sub_zero]
  refine ⟨s,fun hit bad => ?_,fun hit => ?_⟩
  · rw [add_sub_right_comm]
    cases bad
    · simpa only [if_pos hit,sub_nonneg,if_true,Bool.false_eq_true,if_false] using q
    · simpa only [if_pos hit,sub_nonneg,if_true] using p
  · rw [add_sub_right_comm]
    rw [add_sub_right_comm]
    simpa only [hit,le_refl,same,sub_zero,sub_nonneg,if_true,Bool.false_eq_true,if_false] using l

#print axioms liveTest_ok
end Erdos151.Cap21.Nested.Duo
