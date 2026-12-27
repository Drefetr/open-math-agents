import InitialProfiles
import InitialTerminal
import ComponentDual

/-! Simultaneously cover every rate for the initial links and every
    finite combination of four-crossing and original component prices. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (Rule HostRule HostPriced)
open Erdos151.PriceCheck.Paired.Live.Initial
open Erdos151.PriceCheck.Paired.Live.Components (extraO)
open Erdos151.Cap19 (Bounds)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open At178 (ws_plus hostSum_eq)

variable {n : ℕ} {D : ℤ} {L : Profile} {U : Entries} {a : Offer} {w : Prices}

private theorem tally_mul (L : Profile) (U : Entries) (b : ℤ)
    (f : CutRow → ℤ → Erdos151.PriceCheck.Paired.Live.Label → ℤ) :
    tally L U (fun x d u => b*f x d u) = b*tally L U f := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp; ring

private theorem gain_cons (L : Profile) (U : Entries) (c : Fee) (cs : List Fee) :
    tally L U (bonuses (c::cs)) =
      (c.rate:ℤ)*(tally L U (crossingGain c.threshold)) + tally L U (bonuses cs) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]; ring

private theorem overflow_cons (L : Profile) (c : Fee) (cs : List Fee) :
    ws L (fun y => if y.gone then overflows (c::cs) y.e else 0) =
      (c.rate:ℤ)*(crossOverflow c.threshold L) +
      ws L (fun y => if y.gone then overflows cs y.e else 0) := by
  rw [crossOverflow,← Seven.ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [overflows]

theorem cross_payment (cs : List Fee) (h : ∀ r, 0 ≤ crossBalance r L U) :
    0 ≤ tally L U (bonuses cs) + (reserve cs:ℤ)*(jointSeven L (tags U)).slack2 +
      ws (withTags L (tags U)) (fun y => if y.gone then overflows cs y.e else 0) := by
  rw [hostSum_eq L (tags U) (f := fun y => if y.gone then overflows cs y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph,Sample.gone])]
  induction cs with
  | nil =>
    have zero : tally L U (bonuses []) = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      cases e : (stayRows L)[u.1.index]? <;> simp [bonuses]
    rw [zero]
    simp [reserve,overflows,ws]
  | cons c cs ih =>
    rw [gain_cons,overflow_cons]
    have step := mul_le_mul_of_nonneg_left (h c.threshold) (Int.natCast_nonneg c.rate)
    simp only [crossBalance,reserve,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat] at ih step ⊢
    linear_combination ih + step

def hostPaid (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (a : Offer) (r : HostRule) : Prop :=
  D*r.bonus (atOrder n) ≤ tally L U (r.reward a) +
    ws (withTags L (tags U)) (fun y => (if y.role = last then r.final y.e else 0) +
      (if y.gone then r.overflow y.e else 0)) +
    (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2

theorem exits_payment {r : Rule}
    (ok : ∀ t, 0 ≤ componentBalance t L U) (endpoint : 0 ≤ linkBalance L U)
    (four : ∀ t, 0 ≤ crossBalance t L U)
    (paid : profilePaid n D L U (w.reduced a) r)
    (funded : w.required ≤ a.b.paid) : hostPaid n D L U a (w.combine r) := by
  unfold hostPaid
  have add := component_payment w.base.charges ok
  have fees := cross_payment w.fees four
  unfold linkBalance at endpoint
  have link := mul_le_mul_of_nonneg_left endpoint (Int.natCast_nonneg w.rate)
  rw [mul_zero,mul_add] at link
  have eq := credit funded (jointSeven L (tags U)).slack2
  unfold profilePaid at paid
  dsimp only [Prices.combine]
  have splitO : (fun y : Sample =>
      if y.gone then extraO w.base.charges y.e + overflows w.fees y.e else 0) =
      (fun y => (if y.gone then extraO w.base.charges y.e else 0) +
        (if y.gone then overflows w.fees y.e else 0)) := by
    funext y
    by_cases g : y.gone <;> simp [g]
  rw [tally_add,tally_add,tally_add,tally_mul,ws_plus,splitO,ws_plus]
  dsimp only [Prices.reduced] at paid eq ⊢
  omega

theorem exitsBy {r : Rule} (h : jointLive n D L U)
    (ok : ∀ t, 0 ≤ componentBalance t L U) (endpoint : 0 ≤ linkBalance L U)
    (four : ∀ t, 0 ≤ crossBalance t L U)
    (paid : profilePaid n D L U (w.reduced a) r)
    (funded : w.required ≤ a.b.paid) (l : Bounds) :
    ¬ HostPriced (atOrder n) a (w.combine r) 94 35 (-20) l := by
  apply obstructionHost h
  exact exits_payment ok endpoint four paid funded

theorem exitsObstruction (a : Offer) (w : Prices)
    (h : jointExits n D L U w.base.base.base.sharp) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  intro fit
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  have pay : profilePaid n D L U (w.reduced a) (w.base.base.rule (atOrder n) (-20)) := by
    rw [Erdos151.PriceCheck.Paired.Live.Excess.Prices.rule,if_pos low]
    exact excess_payment _ _ h.1.1
  exact exitsBy h.1.1.1.1.1.1.1 h.1.2 h.2.1 h.2.2 pay fit.funded l fit.toHostPriced

#print axioms cross_payment
#print axioms exits_payment
#print axioms exitsBy
#print axioms exitsObstruction
end Erdos151.Cap21.Limit.LiveCell
