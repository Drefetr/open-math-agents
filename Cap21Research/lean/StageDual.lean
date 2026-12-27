import NineDual
import StageProfiles
import StageTerminal

/-! Simultaneous payment of the live endpoint prices
    in addition to all earlier charges. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (Rule HostRule HostPriced)
open Erdos151.PriceCheck.Paired.Live.Stage
open Erdos151.Cap19 (Bounds)
open At178 (ws_plus)

variable {n : ℕ} {D : ℤ} {L : Profile} {U : Entries} {a : Offer} {w : Prices}

private theorem gain_cons (L : Profile) (U : Entries) (c : Fee) (cs : List Fee) :
    tally L U (bonuses (c::cs)) =
      (c.rate:ℤ)*(tally L U (gain c.test)) + tally L U (bonuses cs) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]; ring

theorem stage_payment (cs : List Fee) (h : ∀ b, 0 ≤ stageBalance b L U) :
    0 ≤ tally L U (bonuses cs) + (reserve cs:ℤ)*(jointSeven L (tags U)).slack2 := by
  induction cs with
  | nil =>
    have zero : tally L U (bonuses []) = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]
    simp [zero,reserve]
  | cons c cs ih =>
    rw [gain_cons]
    have step := mul_le_mul_of_nonneg_left (h c.test) (Int.natCast_nonneg c.rate)
    simp only [stageBalance,reserve,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat] at ih step ⊢
    linear_combination ih + step

theorem stagePaid {r : Rule} (h : jointStage n D L U w.base.base.base.base.base.base.sharp)
    (paid : profilePaid n D L U
      (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced a)))) r)
    (funded : w.required ≤ a.b.paid) : hostPaid n D L U a (w.combine r) := by
  obtain ⟨budget,eq⟩ := credit funded (jointSeven L (tags U)).slack2
  have prior := ninePaid h.1 paid budget
  have fees := stage_payment w.fees h.2
  unfold hostPaid at prior ⊢
  dsimp only [Prices.combine]
  rw [tally_add,ws_plus]
  rw [ws_plus] at prior
  dsimp only [Prices.reduced] at prior eq ⊢
  omega

theorem stageObstruction (a : Offer) (w : Prices)
    (h : jointStage n D L U w.base.base.base.base.base.base.sharp) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  intro fit
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  have pay : profilePaid n D L U
      (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced a))))
      (w.base.base.base.base.base.rule (atOrder n) (-20)) := by
    rw [Erdos151.PriceCheck.Paired.Live.Excess.Prices.rule,if_pos low]
    exact excess_payment _ _ h.1.1.1.1.1
  exact obstructionHost h.1.1.1.1.1.1.1.1.1.1 _ (w.rule (atOrder n) (-20)) l
    (stagePaid h pay fit.funded) fit.toHostPriced

#print axioms stage_payment
#print axioms stagePaid
#print axioms stageObstruction
end Erdos151.Cap21.Limit.LiveCell
