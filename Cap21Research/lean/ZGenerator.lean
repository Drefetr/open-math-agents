import BareGenerator
import ZPrices

/-! Retain the old cell check as a fast path. Otherwise enumerate all
    compatible integral Z for each branch, X and candidate first host. -/
namespace Erdos151.PriceCheck.Paired.Live.ZCount
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (branches)

structure Direction where
  base : Bare.Direction
  high : ℕ
  tax : ℤ

def Direction.scalar (d : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  let a := d.base.scalar p m
  {a with rule := adjust a.rule d.high d.tax}

def amounts (k : ℕ) (f : Fork.Support) :=
  (interval 0 (k+1)).filter fun Z => decide (valid k f Z)

theorem mem_amounts {k Z : ℕ} {f : Fork.Support} :
    Z ∈ amounts k f ↔ valid k f Z := by
  simp only [amounts,List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨in_interval (Nat.zero_le _) h.1,h⟩⟩

variable {p : Model} {s k : ℕ} {m : ℤ} {z : CutRow}

theorem sound {d : Direction} (hz : First.Candidate p m z)
    (ok : First.checkColumns p (d.scalar p m) s k m z) :
    let a := d.scalar p m
    let l := First.price p a s k m z
    let r := d.base.base.base.base
    Fits r.branch r.support d.base.base.base.amount d.base.base.light d.base.count d.high z p
      (HostScalar.offer p a k m) r.rates d.base.base.base.rate d.base.base.price d.base.fee d.tax
      s k m l (First.saving p a m z l) := by
  intro a l r
  have h := First.sound_columns hz (fun _ _ _ => rfl) ok
  exact ⟨h.1,h.2⟩

def checkCell (p : Model) (old first : List Fork.Direction) (prior : List Fringe.Direction)
    (eight : List Eight.Direction) (bare : List Bare.Direction) (ds : List Direction)
    (s k : ℕ) (m : ℤ) :=
  Bare.checkCell p old first prior eight bare s k m ||
    (decide (0 < k) && (branches k).all fun b => Fork.choices.all fun f =>
      (Eight.amounts s k b f).all fun u => (interval 0 (Bare.ceiling p k)).all fun X =>
        (amounts k f).all fun Z => (First.roots p m).all fun z => ds.any fun d =>
          let r := d.base.base.base.base
          decide (r.branch = b ∧ r.support = f ∧ d.base.base.base.amount = u.1 ∧
            d.base.base.light = u.2 ∧ d.base.count = X ∧ d.high = Z) &&
          First.checkColumns p (d.scalar p m) s k m z)

theorem checkCell_sound {old first prior eight bare ds}
    (ok : checkCell p old first prior eight bare ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (Bare.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (Nat.ne_of_gt (of_decide_eq_true pos))]
  intro b hb f h t fit X hx Z hZ z hz
  have fs := List.all_eq_true.mp (List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)) f
    (Fork.mem_choices f)
  have xs := List.all_eq_true.mp fs (h,t) (Eight.mem_amounts.mpr fit)
  have zs := List.all_eq_true.mp xs X (in_interval (Nat.zero_le _) hx)
  have roots := List.all_eq_true.mp zs Z (mem_amounts.mpr hZ)
  have mem : z ∈ First.roots p m :=
    List.mem_filter.mpr ⟨First.mem_row hz.1 hz.2.1,decide_eq_true hz.2.2⟩
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp roots z mem)
  obtain ⟨same,okd⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,_,_,_,_,_,sound hz okd⟩

#print axioms mem_amounts
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.ZCount
