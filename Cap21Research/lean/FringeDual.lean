import FirstDual
import FringePrices

/-! A lower bound on H for arbitrary assignments, and duality for
    the exact count with either sign of its price. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices fringe)

variable {b : Branch} {f : Support} {h n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {credit : ℕ} {rate : ℤ}

/-- A difference of selectors is at most the indicator of broad-only
    membership, even without assuming nestedness on the input labels. -/
theorem fringeDifference (b : Branch) (L : Profile) (U : Entries) :
    tally L U (Shared.gain b .difference) ≤ (supportMass L U).1 := by
  change _ ≤ tally L U fringe
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    refine add_le_add ?_ ih
    cases e : (stayRows L)[u.1.index]? with
    | none => exact le_rfl
    | some row =>
      exact mul_le_mul_of_nonneg_left (Fringe.difference_le _ _ _ _) (Int.natCast_nonneg _)

theorem jointFringe.lower {sharp : Bool} (profile : jointFringe b f h n D L U sharp) :
    Fringe.floor b f ≤ h := by
  obtain ⟨⟨fork,_⟩,eq⟩ := profile
  have live : jointLive n D L U := fork.1.1.1.1.1.1.1.1.1.1.1.1.1
  have pos := live.1.1.1.2.1.1
  have step := fork.1.2 .difference
  have zero : sharedOver .difference L = 0 := by simp [sharedOver,Shared.overflow,ws]
  simp only [sharedBalance,sharedBase,zero,Shared.target,Shared.share,Nat.cast_zero,zero_mul,
    add_zero,sub_nonneg] at step
  have diff := step.trans ((fringeDifference b L U).trans_eq eq)
  have le := le_of_mul_le_mul_left diff pos
  have on := fork.2.1.1
  rw [eq] at on
  apply max_le
  · split
    · rename_i hf
      simp only [Fork.passes,hf,if_true] at on
      by_contra! low
      have : h = 0 := by omega
      rw [this,Nat.cast_zero,mul_zero] at on
      omega
    · exact Nat.zero_le _
  · omega

theorem fringePaid {r : HostRule} (paid : hostPaid n D L U a r)
    (eq : (supportMass L U).1 = D*h) (rate : ℤ) :
    hostPaid n D L U a (Fringe.adjust r h rate) := by
  have scale (V : Entries) :
      tally L V (fun x d u => rate * fringe x d u) = rate * tally L V fringe := by
    induction V with
    | nil => simp [tally]
    | cons u us ih =>
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      cases e : (stayRows L)[u.1.index]? <;> simp; ring
  change tally L U fringe = D*h at eq
  unfold hostPaid at paid ⊢
  simp only [Fringe.adjust,tally_add,scale,eq]
  linear_combination paid

theorem fringeObstruction (unit : firstUnit D L z)
    (profile : jointFringe b f h n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ Fringe.Fits b f h z (atOrder n) a w rate 94 35 (-20) l credit := by
  intro fit
  have fork := profile.1.1
  have live : jointLive n D L U := fork.1.1.1.1.1.1.1.1.1.1.1.1.1
  have paid := fringePaid (forkFunding a w fork fit.funded) profile.2 rate
  exact obstructionByColumns unit live paid fit.toColumns

#print axioms fringeDifference
#print axioms jointFringe.lower
#print axioms fringePaid
#print axioms fringeObstruction
end Erdos151.Cap21.Limit.LiveCell
