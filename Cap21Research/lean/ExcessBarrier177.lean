import ExcessObstruction177

/-! The high-excess assignment also pays for any finite list of
    linear inequalities in N and E that hold at N = 20 and E = 30.
    This is an obstruction statement only. No validity assumption
    about such additional inequalities on graphs is required. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (Rule TenCut)

/-- Price a E + b (N - 20) ≥ c at a nonnegative rate. -/
structure ExcessLine where
  a : ℤ
  b : ℤ
  c : ℤ
  rate : ℕ

def ExcessLine.cut (p : ExcessLine) : TenCut :=
  { tens := 0, count := p.b, excess := 0, energy := p.a, contacts := 0, target := p.c + 19*p.b }

def addLines (r : Rule) (ps : List ExcessLine) : Rule :=
  ps.foldl (fun old p => p.cut.extend old p.rate) r

private theorem line_total (p : ExcessLine) (L : Profile) (U : Entries) :
    tally L U (fun _ _ u => p.cut.row u) +
        ws L (fun y => if y.role = last then p.cut.last y.e else 0) =
      p.a * (tally L U (fun _ _ u => u.extra) + lastExtra L) +
        p.b * tally L U (fun _ _ u => u.onSet) := by
  have final : ws L (fun y => if y.role = last then p.cut.last y.e else 0) =
      p.a * lastExtra L := by
    rw [lastExtra,← Seven.ws_mul]
    congr 1
    funext y
    split <;> simp [ExcessLine.cut,TenCut.last]
  rw [final]
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    cases e : (stayRows L)[u.1.index]? <;> simp [TenCut.row,ExcessLine.cut] at ih ⊢ <;>
      linear_combination ih

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem highCoordinates177 :
    tally ExcessHigh177Hosts ExcessHigh177Entries (fun _ _ u => u.extra) +
      lastExtra ExcessHigh177Hosts = 120 ∧
    tally ExcessHigh177Hosts ExcessHigh177Entries (fun _ _ u => u.onSet) = 76 := by
  decide +kernel

theorem payLinesAtHigh {L : Profile} {U : Entries}
    (energy : tally L U (fun _ _ u => u.extra) + lastExtra L = 120)
    (count : tally L U (fun _ _ u => u.onSet) = 76)
    (a : Offer) (r : Rule) (ps : List ExcessLine)
    (old : profilePaid 177 4 L U a r)
    (admitHigh : ∀ p ∈ ps, p.c ≤ 30*p.a) :
    profilePaid 177 4 L U a (addLines r ps) := by
  induction ps generalizing r with
  | nil => exact old
  | cons p ps ih =>
    apply ih (p.cut.extend r p.rate) _ (fun q h => admitHigh q (List.mem_cons_of_mem _ h))
    apply extend_profile p.cut p.rate old
    rw [line_total,energy,count]
    have := admitHigh p (by simp)
    simp only [ExcessLine.cut]
    omega

theorem payLines177 (a : Offer) (r : Rule) (ps : List ExcessLine)
    (old : profilePaid 177 4 ExcessHigh177Hosts ExcessHigh177Entries a r)
    (admitHigh : ∀ p ∈ ps, p.c ≤ 30*p.a) :
    profilePaid 177 4 ExcessHigh177Hosts ExcessHigh177Entries a (addLines r ps) :=
  payLinesAtHigh highCoordinates177.1 highCoordinates177.2 a r ps old admitHigh

#print axioms payLinesAtHigh
#print axioms highCoordinates177
#print axioms payLines177
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (Priced)

/-- Even after adding these lines to all the earlier prices, an
    offer cannot fit the obstruction cell. -/
theorem excessBarrier177 (a : PriceCheck.Paired.Offer)
    (w : PriceCheck.Paired.Live.Excess.Prices) (l : Bounds) (ps : List ExcessLine)
    (admitHigh : ∀ p ∈ ps, p.c ≤ 30*p.a) :
    ¬ Priced (problem 177) a (addLines w.strong ps) 94 35 (-20) l := by
  have h := excessBoth177 excessHighWitness177 w.base.sharp
  exact obstructionBy h.1.1.1.1.1 a _ l (payLines177 a w.strong ps (excess_payment a w h) admitHigh)

#print axioms excessBarrier177
end Erdos151.Cap21.Paired
