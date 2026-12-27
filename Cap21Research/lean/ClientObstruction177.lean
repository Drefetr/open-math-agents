import Client177
import ClientTerminal
import IntrinsicObstruction177

/-! An obstruction for arbitrary fitted costs, with the same effective
    client payment that was proved on the terminal graph. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live.Client
open Erdos151.Cap19 (Bounds)
open At178 (ws_plus hostSum_eq)
open Seven (ws_mul)

private theorem gains (a : Offer) (w : Prices) (L : Profile) (U : Entries) :
    tally L U (w.strong.reward a) = tally L U (w.base.strong.reward a) +
      (w.clients:ℤ)*tally L U (fun _ _ u => weight u) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [reward_eq]; ring

private theorem final_gain (w : Prices) (L : Profile) (U : Entries) :
    ws (withTags L (tags U)) (fun y => if y.role = last then w.strong.final y.e else 0) =
      ws (withTags L (tags U)) (fun y => if y.role = last then w.base.strong.final y.e else 0) +
      (w.clients:ℤ)*ws L (fun y => if y.role = last then lastWeight y.e else 0) := by
  have ho := hostSum_eq L (tags U) (f := fun y => if y.role = last then lastWeight y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph])
  rw [← ho,← ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [Prices.strong]

theorem clientObstruction {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    (h : jointClients n D L U) (a : Offer) (w : Prices) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  unfold Fits
  rw [Prices.rule,if_pos low]
  apply obstructionBy h.1.1
  rw [gains,final_gain]
  change D*(w.base.strong.bonus (atOrder n) + (w.clients:ℤ)*41) ≤ _
  have pay := mul_le_mul_of_nonneg_left h.2 (Int.natCast_nonneg w.clients)
  unfold clientScore at pay
  linarith only [sharp_payment h.1 a w.base,pay]

#print axioms clientObstruction
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live.Client (Prices)

theorem clientObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Client.Fits (problem 177) a w 94 35 (-20) l :=
  clientObstruction clientWitness177 a w l

theorem clientRejects177 (d : PriceCheck.Paired.Live.Client.Direction) :
    PriceCheck.Paired.Live.Client.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => clientObstruction177 _ _ _ (PriceCheck.Paired.Live.Client.sound ok)

theorem clientNotCovered177 : ¬ PriceCheck.Paired.Live.Client.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact clientObstruction177 a w l fit

theorem clientCovered178 : PriceCheck.Paired.Live.Client.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := intrinsicCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Client.lift fit⟩

#print axioms clientObstruction177
#print axioms clientRejects177
#print axioms clientNotCovered177
#print axioms clientCovered178
end Erdos151.Cap21.Paired
