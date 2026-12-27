import ComponentProfiles
import ComponentTerminal
import ExcessObstruction177

/-! Dual payment on the same weighted hosts and labels. No enumeration
    of offers, or assumption about the search shortlist, is needed. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (Rule HostRule HostPriced)
open Erdos151.PriceCheck.Paired.Live.Components
open Erdos151.Cap19 (Bounds)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open At178 (ws_plus hostSum_eq)

variable {n : ℕ} {D : ℤ} {L : Profile} {U : Entries} {a : Offer} {w : Prices}

private theorem tally_add (L : Profile) (U : Entries)
    (f g : CutRow → ℤ → Erdos151.PriceCheck.Paired.Live.Label → ℤ) :
    tally L U (fun x d u => f x d u + g x d u) = tally L U f + tally L U g := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp; ring

private theorem gain_cons (L : Profile) (U : Entries) (c : Charge) (cs : List Charge) :
    tally L U (extraGain (c::cs)) =
      (c.rate:ℤ)*(2*tally L U (gain c.threshold)) + tally L U (extraGain cs) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [extraGain]; ring

private theorem overflow_cons (L : Profile) (c : Charge) (cs : List Charge) :
    ws L (fun y => if y.gone then extraO (c::cs) y.e else 0) =
      (c.rate:ℤ)*(38*overflowSum c.threshold L) +
      ws L (fun y => if y.gone then extraO cs y.e else 0) := by
  rw [overflowSum,← Seven.ws_mul,← Seven.ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [extraO]

theorem component_payment (cs : List Charge) (h : ∀ r, 0 ≤ componentBalance r L U) :
    0 ≤ tally L U (extraGain cs) + (share cs:ℤ)*(jointSeven L (tags U)).slack2 +
      ws (withTags L (tags U)) (fun y => if y.gone then extraO cs y.e else 0) := by
  rw [hostSum_eq L (tags U) (f := fun y => if y.gone then extraO cs y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph,Sample.gone])]
  induction cs with
  | nil =>
    have zero : tally L U (extraGain []) = 0 := by
      apply List.sum_eq_zero
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      cases e : (stayRows L)[u.1.index]? <;> simp [extraGain]
    rw [zero]
    simp [share,extraO,ws]
  | cons c cs ih =>
    rw [gain_cons,overflow_cons]
    have step := mul_le_mul_of_nonneg_left (h c.threshold) (Int.natCast_nonneg c.rate)
    simp only [componentBalance,share,List.map_cons,List.sum_cons,Nat.cast_add,Nat.cast_mul,
      Nat.cast_ofNat] at ih step ⊢
    linear_combination ih + step

/-- Apply the component charges to any funded live rule. -/
def withComponents (w : Prices) (r : Rule) : HostRule :=
  ⟨fun a x d u => r.reward (w.reduced a) x d u + extraGain w.charges x d u,
    r.final, extraO w.charges, r.bonus⟩

theorem componentBy {r : Rule} (h : jointLive n D L U)
    (ok : ∀ t, 0 ≤ componentBalance t L U)
    (paid : profilePaid n D L U (w.reduced a) r)
    (funded : share w.charges ≤ a.b.paid) (l : Bounds) :
    ¬ HostPriced (atOrder n) a (withComponents w r) 94 35 (-20) l := by
  apply obstructionHost h
  have add := component_payment w.charges ok
  have eq := credit funded (jointSeven L (tags U)).slack2
  unfold profilePaid at paid
  dsimp only [withComponents]
  rw [tally_add,ws_plus]
  dsimp only [Prices.reduced] at paid eq ⊢
  omega

theorem componentObstruction (a : Offer) (w : Prices)
    (h : jointComponents n D L U w.base.base.sharp) (l : Bounds) :
    ¬ Fits (atOrder n) a w 94 35 (-20) l := by
  intro fit
  have low : -20 + 2*(atOrder n).width ≤ 6 := by change (-20:ℤ)+2*13 ≤ 6; decide
  have pay : profilePaid n D L U (w.reduced a) (w.base.rule (atOrder n) (-20)) := by
    rw [Erdos151.PriceCheck.Paired.Live.Excess.Prices.rule,if_pos low]
    exact excess_payment _ _ h.1
  exact componentBy h.1.1.1.1.1.1 h.2 pay fit.funded l fit.toHostPriced

#print axioms component_payment
#print axioms componentBy
#print axioms componentObstruction
end Erdos151.Cap21.Limit.LiveCell
