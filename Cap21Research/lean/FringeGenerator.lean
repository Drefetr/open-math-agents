import FringePrices
import FirstGenerator

/-! Enumerate only integer counts compatible with the support flag
    and the two layer counts. Prices may depend on the first host. -/
namespace Erdos151.PriceCheck.Paired.Live.Fringe
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Layers (Branch branches)

structure Direction where
  base : Fork.Direction
  amount : ℕ
  rate : ℤ

def Direction.scalar (d : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  let a := d.base.scalar p m
  {a with rule := adjust a.rule d.amount d.rate}

def amounts (s k : ℕ) (b : Branch) (f : Fork.Support) :=
  (List.range (s-(k+1)+1)).filter fun h => decide (valid s k b f h)

variable {p : Model} {s k : ℕ} {m : ℤ} {z : CutRow}

theorem mem_amounts {b f h} : h ∈ amounts s k b f ↔ valid s k b f h := by
  simp only [amounts,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨Nat.lt_succ_of_le h.2.2,h⟩⟩

theorem sound {d : Direction} (hz : First.Candidate p m z)
    (ok : First.checkColumns p (d.scalar p m) s k m z) :
    let a := d.scalar p m
    let l := First.price p a s k m z
    Fits d.base.branch d.base.support d.amount z p (HostScalar.offer p a k m) d.base.rates
      d.rate s k m l (First.saving p a m z l) := by
  intro a l
  have h := First.sound_columns hz (fun _ _ _ => rfl) ok
  exact ⟨h.1,h.2⟩

def checkCell (p : Model) (old first : List Fork.Direction) (ds : List Direction) (s k : ℕ) (m : ℤ) :=
  First.checkCell p old first s k m ||
    (decide (0 < k) && (branches k).all fun b => Fork.choices.all fun f =>
      (amounts s k b f).all fun h => (First.roots p m).all fun z =>
        ds.any fun d => decide (d.base.branch = b ∧ d.base.support = f ∧ d.amount = h) &&
          First.checkColumns p (d.scalar p m) s k m z)

theorem checkCell_sound {old first ds} (ok : checkCell p old first ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with prev|more
  · exact inherit_cell (First.checkCell_sound prev)
  obtain ⟨pos,all⟩ := Bool.and_eq_true_iff.mp more
  rw [Cell,if_neg (Nat.ne_of_gt (of_decide_eq_true pos))]
  intro b hb f h fit z hz
  have fs := List.all_eq_true.mp all b (Layers.mem_branches.mpr hb)
  have hs := List.all_eq_true.mp fs f (Fork.mem_choices f)
  have zs := List.all_eq_true.mp hs h (mem_amounts.mpr fit)
  have mem : z ∈ First.roots p m :=
    List.mem_filter.mpr ⟨First.mem_row hz.1 hz.2.1,decide_eq_true hz.2.2⟩
  obtain ⟨d,_,test⟩ := List.any_eq_true.mp (List.all_eq_true.mp zs z mem)
  obtain ⟨same,okd⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨rfl,rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,_,_,sound hz okd⟩

#print axioms mem_amounts
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Fringe
