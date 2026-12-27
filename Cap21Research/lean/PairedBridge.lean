import PairedTerminal
import Bid162
import PairFit178

/-! The order-178 packed tables use host columns at 179. Normalize the
    three active bounds to the actual order, leaving the prices intact. -/
namespace Erdos151.Cap20.Paired

/-- The new host and degree prices specialise to the existing cap-20 model. -/
theorem model162_eq :
    PriceCheck.Paired.model 20 162 20 16 bill20 (fun j => flo19 j) = model162 := rfl

theorem child162 : PriceCheck.Paired.ChildFloor model162 := by
  intro t
  change 0 ≤ (flo19 t : ℤ) ∧
    Erdos151.GeneralAllowance.ComparisonEdgeFloor (N:=162) 19 t ((flo19 t:ℤ).toNat)
  rw [Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _,floor19 t⟩

#print axioms model162_eq
#print axioms child162
end Erdos151.Cap20.Paired

namespace Erdos151.Cap21.Paired
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck (Model)
open Erdos151.PriceCheck

def problem (n : ℕ) := PriceCheck.Paired.model 21 n 20 16 bill21 (fun m => flo20 m)

theorem child (n : ℕ) : PriceCheck.Paired.ChildFloor (problem n) := by
  intro t
  change 0 ≤ (flo20 t : ℤ) ∧
    Erdos151.GeneralAllowance.ComparisonEdgeFloor (N:=n) 20 t ((flo20 t:ℤ).toNat)
  rw [Int.toNat_natCast]
  exact ⟨Int.natCast_nonneg _,floor20 t⟩

def Direction.offer (d : Direction) : PriceCheck.Paired.Offer :=
  ⟨d.b.toBid,d.b.crossing,d.penalty,d.cost⟩

def normalize (d : Direction) (l : Bounds) : Bounds :=
  let δ := 4*(d.b.f:ℤ)
  {l with stay := l.stay+δ, pre := l.pre+δ, last := l.last+δ}

private theorem line178 (b : Bid) (k : ℕ) (tag : Bool) (d : ℕ) :
    (problem 178).line b.toBid k tag d = b.line (k+1) tag d := by
  simp only [Model.line,problem,PriceCheck.Paired.model,Bid.line,Z,
    show 179-1-(k+1) = 178-1-k by omega]

private theorem host178_eq (b : Bid) (s : ℕ) (x : CutRow) :
    (problem 178).host b.toBid s x =
      b.host s x + (if x.live then 4*(b.f:ℤ) else 0) := by
  simp only [problem,PriceCheck.Paired.model,Bid.host,hostBase,CutRow.activeAt,CutRow.activeCharge]
  split <;> ring

private theorem stay178 (b : Bid) (x : CutRow) (on : x.live = true) (m : ℤ) :
    (problem 178).stay b.toBid m x = b.surv m x + 4*(b.f:ℤ) := by
  rw [Model.stay,host178_eq,if_pos on]
  change b.host 0 x + 4*(b.f:ℤ) + (if 2*(x.h:ℤ) ≤ m+26 then (b.reserve:ℤ) else 0) +
    (b.cuts.map fun j => row21 j m x false 0 0).sum = _
  unfold Bid.surv
  omega

private theorem pick178 (d : Direction) (x : CutRow) (on : x.live = true)
    (m : ℤ) (pre : Bool) (e B : ℤ) :
    PriceCheck.Paired.pick (problem 178) d.offer m x pre e B =
      d.b.selected m x pre e B - d.fee x + 4*(d.b.f:ℤ) := by
  unfold PriceCheck.Paired.pick Model.pick
  simp only [Direction.offer,host178_eq,on,if_true]
  have cuts : (d.b.cuts.map fun j => (problem 178).cut j m x pre e B) =
      (d.b.cuts.map fun j => row21 j m x pre e B) := rfl
  rw [cuts]
  unfold Bid.selected PriceCheck.Paired.Offer.fee Direction.fee
  dsimp only
  omega

private theorem strict178 (d : Direction) (l : Bounds) {s k : ℕ} (hk : k+1 ≤ s) (m : ℤ) :
    (problem 178).total (normalize d l) s k < (problem 178).target d.b.toBid s k m ↔
      total l s k < target d.b s k m := by
  have cnt : ((s-(k+1):ℕ):ℤ) + k + 1 = (s:ℤ) := by omega
  have eq : (problem 178).total (normalize d l) s k = total l s k + 4*(s:ℤ)*d.b.f := by
    change total (normalize d l) s k = _
    unfold total
    simp only [normalize]
    linear_combination 4*(d.b.f:ℤ) * cnt
  rw [eq]
  change total l s k + 4*(s:ℤ)*d.b.f < d.b.target s k m ↔ _
  unfold target
  omega

set_option maxHeartbeats 1800000 in
theorem fits178_iff {d : Direction} {l : Bounds} {s k : ℕ} {m : ℤ} (hk : k+1 ≤ s) :
    Fits d s k m l ↔ PriceCheck.Paired.Fits (problem 178) d.offer s k m (normalize d l) := by
  constructor
  · intro h
    refine ⟨h.funded,?_,?_,?_,?_,?_,?_,(strict178 d l hk m).mpr h.strict⟩
    · intro x v off
      simp only [normalize,Direction.offer,host178_eq,off,Bool.false_eq_true,if_false,add_zero]
      exact h.off _ v off
    · intro x v on
      simp only [normalize,Direction.offer,stay178 _ _ on]
      have := h.stay x v on
      omega
    · intro x v on e B lo hi left right hit
      rw [pick178 _ _ on]
      exact add_le_add_left (h.pre x v on e B lo hi left right hit) _
    · intro x v on e B lo hi left right hit
      rw [pick178 _ _ on]
      exact add_le_add_left (h.last x v on e B lo hi left right hit) _
    · intro i hi
      simp only [normalize,Direction.offer,line178]
      exact h.idle i hi
    · intro x on i j di dj w
      simp only [normalize,Direction.offer,line178]
      exact h.pair x on i j di dj w
  · intro h
    refine ⟨h.funded,?_,?_,?_,?_,?_,?_,(strict178 d l hk m).mp h.strict⟩
    · intro x v off
      have t := h.off x v off
      simp only [normalize,Direction.offer,host178_eq,off,Bool.false_eq_true,if_false,add_zero] at t
      exact t
    · intro x v on
      have t := h.stay x v on
      simp only [normalize,Direction.offer,stay178 _ _ on] at t
      omega
    · intro x v on e B lo hi left right hit
      have t := h.pre x v on e B lo hi left right hit
      rw [pick178 _ _ on] at t
      exact le_of_add_le_add_right t
    · intro x v on e B lo hi left right hit
      have t := h.last x v on e B lo hi left right hit
      rw [pick178 _ _ on] at t
      exact le_of_add_le_add_right t
    · intro i hi
      have t := h.idle i hi
      simp only [normalize,Direction.offer,line178] at t
      exact t
    · intro x on i j di dj w
      have t := h.pair x on i j di dj w
      simp only [normalize,Direction.offer,line178] at t
      exact t

theorem transfer178 (cover : Covered) : PriceCheck.Paired.Covered (problem 178) := by
  intro s k sk sn m lo hi
  change 20+k ≤ s at sk
  obtain ⟨d,l,h⟩ := cover s k sk sn m lo hi
  exact ⟨_,_,(fits178_iff (by omega)).mp h⟩

#print axioms child
#print axioms fits178_iff
#print axioms transfer178
end Erdos151.Cap21.Paired
