import FrontierPlan
import Inputs179

/-! Use the certified 27,132 deletion columns. The staircase for a
    positive ceiling quotient needs only thirteen threshold tests. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired
open Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

set_option maxHeartbeats 4000000

def staircase {k : ℕ} {f : ℕ → ℤ} (a : V k f) (n : ℕ) :
    V k (fun i => min (n:ℤ) (max 0 ((f i+5)/6))) :=
  match n with
  | 0 => (V.const k 0).cast (by intro i; omega)
  | n+1 =>
    ((staircase a n).add ((a.sub (V.const _ (6*(n:ℤ)+1))).gate
      (V.const _ 1))).cast (by
        intro i
        push_cast
        split
        · rename_i h
          have e : (n:ℤ)+1 ≤ (f i+5)/6 := by omega
          omega
        · rename_i h
          have e : (f i+5)/6 ≤ n := by omega
          omega)

def capped (H l e B : ℤ) :=
  if H < 3*e+2*B then 8+2*e-l else -min 13 (due H l B)

def part (d : Inputs) (H : ℤ) :
    Column true (fun y => capped H y.1.excess y.2.1 y.2.2) :=
  let h := d.onheight.add (V.const _ 26)
  let twice := (V.mul 2 (h.sub (V.const _ H))).add (V.mul 6 d.onexcess)
  let late := staircase (twice.sub (V.mul 3 d.onloss)) 13
  let early := ((V.const _ 8).add d.onloss).sub d.onexcess
  (((h.sub (V.const _ (H+1))).gate (early.add late)).sub late).cast (by
    intro i
    simp only [capped,due]
    push_cast
    split <;> split <;> omega)

def weighted (d : Inputs) (rs : List (ℤ × ℕ)) :
    Column true (fun y =>
      (rs.map fun t => 2*(t.2:ℤ)*capped t.1 y.1.excess y.2.1 y.2.2).sum) :=
  match rs with
  | [] => (V.const _ 0).cast (by simp)
  | j :: rest => ((V.scale (2*(j.2:ℤ)) (part d j.1)).add (weighted d rest)).cast
      (by intro i; simp only [List.map_cons,List.sum_cons])

def extended : Bid := ⟨offer.b,offer.crossing⟩

def vec (d : Inputs) (pre : Bool) :=
  let fee := V.scale (2*(offer.b.paid:ℤ)) (d.ontax.sub d.ontwice)
  let lift := weighted d rates
  let price := (((pickVec d extended (-20) pre).sub fee).add (V.const _ (8*(offer.b.f:ℤ)))).add lift
  if pre then
    ((d.onheight.sub (V.const _ (-20))).gate
      ((V.const _ limits.pre).sub price)).nonneg
  else
    let extra := V.mul 5275264 ((V.const _ 8).add d.onloss)
    (((V.const _ (-20)).sub d.onheight).gate
      ((V.const _ limits.last).sub (price.add extra))).nonneg

#print axioms staircase
end Erdos151.Cap21.Limit.Frontier
