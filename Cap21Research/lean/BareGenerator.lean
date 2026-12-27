import EightGenerator
import BarePrices

/-! Enumerate X on every compatible pair of exact counts. Earlier
    certificates short-circuit the enumeration. -/
namespace Erdos151.PriceCheck.Paired.Live.Bare
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (Branch branches)

structure Direction where
  base : Eight.Direction
  count : ℕ
  fee : ℤ

def Direction.scalar (d : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  let a := d.base.scalar p m
  {a with rule := adjust a.rule d.count d.fee}

variable {p : Model} {s k : ℕ} {m : ℤ} {z : CutRow}

theorem sound {d : Direction} (hz : First.Candidate p m z)
    (ok : First.checkColumns p (d.scalar p m) s k m z) :
    let a := d.scalar p m
    let l := First.price p a s k m z
    Fits d.base.base.base.branch d.base.base.base.support d.base.base.amount d.base.light d.count z p
      (HostScalar.offer p a k m) d.base.base.base.rates d.base.base.rate d.base.price d.fee s k m l
      (First.saving p a m z l) := by
  intro a l
  have h := First.sound_columns hz (fun _ _ _ => rfl) ok
  exact ⟨h.1,h.2⟩

def checkCell (p : Model) (old first : List Fork.Direction)
    (prior : List Fringe.Direction) (eight : List Eight.Direction) (ds : List Direction)
    (s k : ℕ) (m : ℤ) :=
  Eight.checkCell p old first prior eight s k m ||
    (decide (0 < k) && (branches k).all fun b => Fork.choices.all fun f =>
      (Eight.amounts s k b f).all fun u => (interval 0 (ceiling p k)).all fun X =>
        (First.roots p m).all fun z => ds.any fun d =>
          decide (d.base.base.base.branch = b ∧ d.base.base.base.support = f ∧
            d.base.base.amount = u.1 ∧ d.base.light = u.2 ∧ d.count = X) &&
          First.checkColumns p (d.scalar p m) s k m z)

theorem checkCell_sound {old first prior eight ds}
    (ok : checkCell p old first prior eight ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (Eight.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (Nat.ne_of_gt (of_decide_eq_true pos))]
  intro b hb f h t fit X hx z hz
  have fs := List.all_eq_true.mp (List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)) f
    (Fork.mem_choices f)
  have xs := List.all_eq_true.mp fs (h,t) (Eight.mem_amounts.mpr fit)
  have zs := List.all_eq_true.mp xs X (in_interval (Nat.zero_le _) hx)
  have mem : z ∈ First.roots p m :=
    List.mem_filter.mpr ⟨First.mem_row hz.1 hz.2.1,decide_eq_true hz.2.2⟩
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp zs z mem)
  obtain ⟨same,okd⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,_,_,_,_,sound hz okd⟩

#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Bare
