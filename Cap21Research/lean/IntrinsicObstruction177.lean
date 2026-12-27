import Intrinsic177
import IntrinsicTerminal
import LiveObstruction177

/-! The same two inequalities fund graph trials and the weighted dual.
    The scalar generator is one particular way to choose an offer. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (reward)
open Erdos151.PriceCheck.Paired.Live.Sharp
open Erdos151.Cap19 (Bounds)
open At178 (ws_plus hostSum_eq)
open Seven (ws_mul)

private theorem gains (a : Offer) (w : Prices) (L : Profile) (U : Entries) :
    tally L U (w.strong.reward a) =
      tally L U (reward a w.base) +
      (w.density:ℤ) * (2 * tally L U (fun _ _ u => u.extra) +
        tally L U (fun _ _ u => u.onSet)) +
      (w.tens:ℤ) * (tally L U (fun _ _ u => tenLink u) +
        tally L U (fun _ _ u => u.onSet)) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [reward_eq,Prices.added]; ring

private theorem final_gain (w : Prices) (L : Profile) (U : Entries) :
    ws (withTags L (tags U)) (fun y => if y.role = last then w.strong.final y.e else 0) =
      ws (withTags L (tags U)) (fun y => if y.role = last then w.base.final y.e else 0) +
        w.last * lastExtra L := by
  have ho := hostSum_eq L (tags U) (f := fun y => if y.role = last then y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph])
  unfold lastExtra
  rw [← ho,← ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [Prices.strong]

theorem sharp_payment {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : jointSharp n D L U) (a : Offer) (w : Prices) :
    D*w.strong.bonus (atOrder n) ≤ tally L U (w.strong.reward a) +
      ws (withTags L (tags U)) (fun y => if y.role = last then w.strong.final y.e else 0) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing +
      (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2 := by
  rw [gains,final_gain]
  change D*(w.base.bonus (atOrder n) + w.target) ≤ _
  linarith only [profile_payment h.1 a w.base,extra_payment h.2 w]

theorem sharpObstruction {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : jointSharp n D L U) (a : Offer) (w : Prices) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  unfold Fits
  rw [Prices.rule,if_pos low]
  exact obstructionBy h.1 a w.strong l (sharp_payment h a w)

#print axioms sharp_payment
#print axioms sharpObstruction
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Sharp (Prices)

theorem intrinsicObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Sharp.Fits (problem 177) a w 94 35 (-20) l :=
  sharpObstruction sharpWitness177 a w l

theorem intrinsicRejects177 (d : PriceCheck.Paired.Live.Sharp.Direction) :
    PriceCheck.Paired.Live.Sharp.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => intrinsicObstruction177 _ _ _ (PriceCheck.Paired.Live.Sharp.sound ok)

theorem intrinsicNotCovered177 : ¬ PriceCheck.Paired.Live.Sharp.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact intrinsicObstruction177 a w l fit

theorem intrinsicCovered178 : PriceCheck.Paired.Live.Sharp.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := liveCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Sharp.lift fit⟩

#print axioms intrinsicObstruction177
#print axioms intrinsicRejects177
#print axioms intrinsicNotCovered177
#print axioms intrinsicCovered178
end Erdos151.Cap21.Paired
