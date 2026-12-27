import SharedDual
import ForkProfiles
import ForkTerminal

/-! Simultaneous payment of the one branch at arbitrary thresholds
    in addition to all earlier charges. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (Rule HostRule HostPriced)
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork
open Erdos151.Cap19 (Bounds)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open At178 (ws_plus hostSum_eq)

variable {b : Branch} {f : Support} {n : ℕ} {D : ℤ} {L : Profile} {U : Entries} {a : Offer} {w : Prices}

private theorem gain_cons (L : Profile) (U : Entries) (c : Fee) (cs : List Fee) :
    tally L U (bonuses f (c::cs)) =
      (c.rate:ℤ)*(tally L U (gain f c.test)) + tally L U (bonuses f cs) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]; ring

private theorem overflow_cons (L : Profile) (c : Fee) (cs : List Fee) :
    ws L (fun y => if y.gone then overflows f (c::cs) y.e else 0) =
      (c.rate:ℤ)*(forkOver f c.test L) +
      ws L (fun y => if y.gone then overflows f cs y.e else 0) := by
  rw [forkOver,← Seven.ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [overflows]

theorem fork_payment (cs : List Fee) (h : ∀ t, 0 ≤ forkBalance b f t D L U) :
    D*targets b f cs ≤ tally L U (bonuses f cs) + (reserve cs:ℤ)*(jointSeven L (tags U)).slack2 +
      ws (withTags L (tags U)) (fun y => if y.gone then overflows f cs y.e else 0) := by
  rw [hostSum_eq L (tags U) (f := fun y => if y.gone then overflows f cs y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph,Sample.gone])]
  induction cs with
  | nil =>
    have zero : tally L U (bonuses f []) = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]
    rw [zero]
    simp [reserve,overflows,ws,targets]
  | cons c cs ih =>
    rw [gain_cons,overflow_cons]
    have step := mul_le_mul_of_nonneg_left (h c.test) (Int.natCast_nonneg c.rate)
    simp only [forkBalance,forkBase,reserve,targets,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul] at ih step ⊢
    linear_combination ih + step

theorem forkPaid {r : Rule} (h : jointFork b f n D L U w.base.base.base.base.base.base.base.base.base.sharp)
    (paid : profilePaid n D L U
      (w.base.base.base.base.base.base.reduced (w.base.base.base.base.base.reduced
        (w.base.base.base.base.reduced (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced a))))))) r)
    (funded : w.required ≤ a.b.paid) : hostPaid n D L U a (w.combine b f r) := by
  obtain ⟨budget,eq⟩ := credit funded (jointSeven L (tags U)).slack2
  have prior := sharedPaid h.1 paid budget
  have fees := fork_payment w.fees h.2.2
  unfold hostPaid at prior ⊢
  dsimp only [Prices.combine]
  have layerO : (fun y : Sample => if y.gone then
      (w.base.combine b r).overflow y.e + overflows f w.fees y.e else 0) =
      (fun y => (if y.gone then (w.base.combine b r).overflow y.e else 0) +
        (if y.gone then overflows f w.fees y.e else 0)) := by
    funext y
    by_cases g : y.gone <;> simp [g]
  rw [tally_add,ws_plus,layerO,ws_plus]
  rw [ws_plus] at prior
  dsimp only [Prices.reduced] at prior eq ⊢
  rw [mul_add]
  omega

theorem forkFunding (a : Offer) (w : Prices)
    (h : jointFork b f n D L U w.base.base.base.base.base.base.base.base.base.sharp)
    (budget : w.required ≤ a.b.paid) : hostPaid n D L U a (w.rule b f (atOrder n) (-20)) := by
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  have pay : profilePaid n D L U
      (w.base.base.base.base.base.base.reduced (w.base.base.base.base.base.reduced
        (w.base.base.base.base.reduced (w.base.base.base.reduced (w.base.base.reduced (w.base.reduced (w.reduced a)))))))
      (w.base.base.base.base.base.base.base.base.rule (atOrder n) (-20)) := by
    rw [Erdos151.PriceCheck.Paired.Live.Excess.Prices.rule,if_pos low]
    exact excess_payment _ _ h.1.1.1.1.1.1.1.1
  exact forkPaid h pay budget

theorem forkObstruction (a : Offer) (w : Prices)
    (h : jointFork b f n D L U w.base.base.base.base.base.base.base.base.base.sharp) (l : Bounds) :
    ¬ Fits b f (atOrder n) a w 94 35 (-20) l := by
  intro fit
  exact obstructionHost h.1.1.1.1.1.1.1.1.1.1.1.1.1 _ (w.rule b f (atOrder n) (-20)) l
    (forkFunding a w h fit.funded) fit.toHostPriced

#print axioms fork_payment
#print axioms forkPaid
#print axioms forkFunding
#print axioms forkObstruction
end Erdos151.Cap21.Limit.LiveCell
