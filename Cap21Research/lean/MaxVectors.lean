import MaxPlan
import Inputs179

/-! Evaluate the inactive and deletion bounds together on the certified
    columns. The price on a first copy applies only at the initial labels.
    The height gate is exact there by the two label upper bounds. -/
namespace Erdos151.Cap21.Limit.MaxScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Adaptive.Trial (initial)

set_option maxHeartbeats 4000000

/-- A lookup by half the nonnegative argument, capped at n. -/
def steps {k : ℕ} {x : ℕ → ℤ} (a : V k x) (f : ℕ → ℤ) (n : ℕ) :
    V k (fun i => f (min n ((x i).toNat/2))) :=
  match n with
  | 0 => (V.const k (f 0)).cast (by intro i; simp)
  | n+1 =>
    ((steps a f n).add ((a.sub (V.const _ (2*((n:ℤ)+1)))).gate
      (V.const _ (f (n+1)-f n)))).cast (by
        intro i
        split
        · rename_i h
          rw [min_eq_left (by omega : n+1 ≤ (x i).toNat/2),
            min_eq_left (by omega : n ≤ (x i).toNat/2)]
          omega
        · rw [min_eq_right (by omega : (x i).toNat/2 ≤ n+1),
            min_eq_right (by omega : (x i).toNat/2 ≤ n)]
          omega)

namespace Plan

def extended (p : Plan) : Bid := ⟨p.b,p.crossing⟩

def offVec (p : Plan) (d : Inputs) :=
  let line := steps d.offwidth (fun t => 2*P.line p.b 35 false (min p.summit t)) 21
  ((V.const _ p.l.idle).sub ((idleVec d p.extended 94).add line)).nonneg

def startVec (d : Inputs) :=
  (((V.mul 3 d.onexcess).add d.ontwice).add (V.mul 2 d.onearly)).sub (V.const _ 42)

def delVec (p : Plan) (d : Inputs) (pre : Bool) :=
  let cap := (V.const _ p.ceiling).sub (startVec d)
  let lift := steps d.onloss (fun e => (p.rule 0 0).deletion pre e) 13
  let fee := V.scale (2*(p.b.paid:ℤ)) (d.ontax.sub d.ontwice)
  let price := (((pickVec d p.extended (-20) pre).sub fee).add (V.const _ (8*(p.b.f:ℤ)))).add lift
  if pre then
    let credit := (d.onheight.sub (V.const _ p.low)).gate
      ((d.onheight.sub (startVec d)).gate (V.const _ p.credit))
    (cap.gate ((d.onheight.sub (V.const _ (-20))).gate
      ((V.const _ p.l.pre).sub (price.add credit)))).nonneg
  else
    (cap.gate (((V.const _ (-20)).sub d.onheight).gate
      ((V.const _ p.l.last).sub price))).nonneg

def vectors (p : Plan) := p.offVec inputs && p.delVec inputs true && p.delVec inputs false

theorem off_ok (p : Plan) (h : p.offVec inputs) {x : CutRow} (v : P.valid x)
    (off : x.live = false) : p.off x := by
  obtain ⟨i,hi,eq⟩ := member (t:=(0,0)) (show ValidRow x from v) off (by simp)
  have e := V.of_nonneg _ h hi
  change 0 ≤ p.l.idle - (idleValue p.extended 94 (lane false i) +
    2*P.line p.b 35 false (min p.summit (min 21 ((lane false i).1.width.toNat/2)))) at e
  rw [eq] at e
  have md : x.m+x.b ≤ 21 := v.2.1
  have ub : x.width.toNat / 2 ≤ 21 := by unfold CutRow.width CutRow.d; omega
  have same : P.host p.b 94 x = idleValue p.extended 94 (x,0,0) := by
    simp [P,atOrder,extended,idleValue,CutRow.excess,CutRow.inactiveAt,CutRow.inactiveCharge,
      CutRow.hitAt,CutRow.hitCharge,CutRow.markFlow,CutRow.activeAt,CutRow.activeCharge,off,
      sub_eq_add_neg,add_assoc]
    ring
  exact decide_eq_true (by rw [same]; simpa only [min_eq_right ub] using sub_nonneg.mp e)

#print axioms off_ok
end Plan
end Erdos151.Cap21.Limit.MaxScreen
