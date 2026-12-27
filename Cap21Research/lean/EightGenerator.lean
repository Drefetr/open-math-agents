import FringeGenerator
import EightPrices

/-! Enumerate the light count for each compatible integer H. Earlier
    successful cells skip the extra enumeration. -/
namespace Erdos151.PriceCheck.Paired.Live.Eight
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (Branch branches)

structure Direction where
  base : Fringe.Direction
  light : ℕ
  price : ℤ

def Direction.scalar (d : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  let a := d.base.scalar p m
  {a with rule := adjust a.rule d.light d.price}

def amounts (s k : ℕ) (b : Branch) (f : Fork.Support) :=
  (Fringe.amounts s k b f).flatMap fun h =>
    ((interval b.light (s-(k+1)-h)).filter fun t => decide (valid s k b f h t)).map
      fun t => (h,t)

variable {p : Model} {s k : ℕ} {m : ℤ} {z : CutRow}

theorem mem_amounts {b f h t} : (h,t) ∈ amounts s k b f ↔ valid s k b f h t := by
  constructor
  · intro v
    obtain ⟨_,_,mem⟩ := List.mem_flatMap.mp v
    obtain ⟨_,ok,eq⟩ := List.mem_map.mp mem
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    exact of_decide_eq_true (List.mem_filter.mp ok).2
  · intro v
    exact List.mem_flatMap.mpr ⟨h,Fringe.mem_amounts.mpr v.1,List.mem_map.mpr
      ⟨t,List.mem_filter.mpr ⟨in_interval v.2.1 (by have := v.2.2.2; omega),decide_eq_true v⟩,rfl⟩⟩

theorem sound {d : Direction} (hz : First.Candidate p m z)
    (ok : First.checkColumns p (d.scalar p m) s k m z) :
    let a := d.scalar p m
    let l := First.price p a s k m z
    Fits d.base.base.branch d.base.base.support d.base.amount d.light z p
      (HostScalar.offer p a k m) d.base.base.rates d.base.rate d.price s k m l
      (First.saving p a m z l) := by
  intro a l
  have h := First.sound_columns hz (fun _ _ _ => rfl) ok
  exact ⟨h.1,h.2⟩

def checkCell (p : Model) (old first : List Fork.Direction)
    (prior : List Fringe.Direction) (ds : List Direction) (s k : ℕ) (m : ℤ) :=
  Fringe.checkCell p old first prior s k m ||
    (decide (0 < k) && (branches k).all fun b => Fork.choices.all fun f =>
      (amounts s k b f).all fun u => (First.roots p m).all fun z =>
        ds.any fun d => decide (d.base.base.branch = b ∧ d.base.base.support = f ∧
          d.base.amount = u.1 ∧ d.light = u.2) && First.checkColumns p (d.scalar p m) s k m z)

theorem checkCell_sound {old first prior ds} (ok : checkCell p old first prior ds s k m) :
    Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (Fringe.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (Nat.ne_of_gt (of_decide_eq_true pos))]
  intro b hb f h t fit z hz
  have fs := List.all_eq_true.mp (List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)) f
    (Fork.mem_choices f)
  have zs := List.all_eq_true.mp fs (h,t) (mem_amounts.mpr fit)
  have mem : z ∈ First.roots p m :=
    List.mem_filter.mpr ⟨First.mem_row hz.1 hz.2.1,decide_eq_true hz.2.2⟩
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp zs z mem)
  obtain ⟨same,okd⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨rfl,rfl,rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,_,_,_,sound hz okd⟩

#print axioms mem_amounts
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Eight
