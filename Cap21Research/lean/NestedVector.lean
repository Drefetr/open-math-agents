import NestedOffer
import PriorityColumns175
import NestedColonroom
import NestedColonH
import NestedColoff21
import NestedColoffholes
import NestedColoffX12
import NestedColoffX16
import NestedColoffX18
import NestedColoffX19
import NestedColoffX20
import NestedColonX0
import NestedColonX4
import NestedColonX6
import NestedColonX8
import NestedColonX10
import NestedColonX12

namespace Erdos151.Cap21.Nested
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Contact (Axis)
set_option maxHeartbeats 2000000

def basis (x : CutRow) (j : ℕ) : ℕ := x.r*x.q + x.a*(2*(x.h+x.r-j))

def onBase (j : ℕ) : Column true (fun y => (basis y.1 j:ℤ)) :=
  if h : j = 0 then Packed.onX0.cast (by intro i; rw [h];rfl) else
  if h : j = 4 then Packed.onX4.cast (by intro i; rw [h];rfl) else
  if h : j = 6 then Packed.onX6.cast (by intro i; rw [h];rfl) else
  if h : j = 8 then Packed.onX8.cast (by intro i; rw [h];rfl) else
  if h : j = 10 then Packed.onX10.cast (by intro i; rw [h];rfl) else
  if h : j = 12 then Packed.onX12.cast (by intro i; rw [h];rfl) else
  ⟨0,0,false,by simp⟩

def offBase (j : ℕ) : Column false (fun y => (basis y.1 j:ℤ)) :=
  if h : j = 12 then Packed.offX12.cast (by intro i; rw [h];rfl) else
  if h : j = 16 then Packed.offX16.cast (by intro i; rw [h];rfl) else
  if h : j = 18 then Packed.offX18.cast (by intro i; rw [h];rfl) else
  if h : j = 19 then Packed.offX19.cast (by intro i; rw [h];rfl) else
  if h : j = 20 then Packed.offX20.cast (by intro i; rw [h];rfl) else
  ⟨0,0,false,by simp⟩

def branchGain (b : Bool) (a : Axis) (x : CutRow) : ℤ :=
  if b then
    (basis x a.inside:ℤ) - max 0 (((2*(173-a.band):ℕ):ℤ)-Contact.links a x)
  else
    (basis x a.outside:ℤ) + 2*min (a.band:ℤ) (((3+(21-x.d)).choose 3-1:ℕ):ℤ)

theorem branchGain_eq (a : Axis) {x : CutRow} {b : Bool} (eq : x.live = b) :
    branchGain b a x = Contact.gain a x := by
  cases b <;>
    simp only [branchGain,Contact.gain,Contact.supply,Contact.tail,Contact.holes,
      basis,eq,Bool.false_eq_true,if_false,if_true,add_zero] <;> omega

def onTerm (d : Inputs) (a : Axis) : Column true (fun y => branchGain true a y.1) :=
  let u := d.ontax.sub Packed.onH
  let links := ((V.mul 2 u).add (V.mul (2*a.inside) (d.onearly.sub (V.const _ 8)))).add
    (V.mul (2*a.outside) Packed.onH)
  let need := (V.const _ 0).maxV ((V.const _ (2*(173-a.band):ℕ)).sub links)
  ((onBase a.inside).sub need).cast (by
    intro i
    simp only [branchGain,if_true,Contact.links]
    push_cast
    ring_nf)

def offTerm (a : Axis) : Column false (fun y => branchGain false a y.1) :=
  let holes := ((V.const _ (a.band:ℤ)).neg.maxV Packed.offholes.neg).neg
  ((offBase a.outside).add (V.mul 2 holes)).cast (by
    intro i
    simp only [branchGain,Bool.false_eq_true,if_false]
    omega)

def portion (b : Bool) (x : CutRow) : Terms → ℤ
  | [] => 0
  | (v,t)::l => (v:ℤ)*branchGain b t x+portion b x l

theorem portion_eq {x : CutRow} {b : Bool} (eq : x.live = b) (ts : Terms) :
    portion b x ts = gain x ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨v,t⟩ := t
    rw [portion,gain,branchGain_eq t eq,ih]

def portions (d : Inputs) (b : Bool) (ts : Terms) : Column b (fun y => portion b y.1 ts) :=
  match ts with
  | [] => (V.const _ 0).cast (by intro i; rfl)
  | (v,t)::l =>
    let term : Column b (fun y => branchGain b t y.1) :=
      match b with
      | true => onTerm d t
      | false => offTerm t
    ((V.mul v term).add (portions d b l)).cast (by intro i; rfl)

def onBonus (d : Inputs) (a : Offer) :=
  (portions d true a.terms).add (V.scale ((a.lower:ℤ)-a.upper) d.onexcess)

def offBonus (d : Inputs) (a : Offer) :=
  (portions d false a.terms).sub (V.mul (a.one+a.n21) Packed.off21)

def lastBonus (a : Offer) : Column true (fun y => endGain a y.1) :=
  (V.mul a.one Packed.onroom).cast (by intro i; rfl)

#print axioms onTerm
#print axioms portions
end Erdos151.Cap21.Nested
