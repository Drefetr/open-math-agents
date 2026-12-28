import MaxSchedule
import SortedProfile177

/-! Variable thresholds for the extinction and trigger prices. Reserve a
separate share of the missed-contact budget before pricing the remaining
seven-neighbour deficits. -/
namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 5000000

structure Terms where
  lightCross : ℕ
  lightM : ℕ
  lightN : ℕ
  broadM : ℕ
  broadN : ℕ
  triggerM : ℕ
  triggerN : ℕ
  fiveM : Fin 24
  nineM : Fin 19
  reserve : ℕ

namespace Terms

variable {b : Layers.Branch} {f : Fork.Support} {h a X : ℕ} {sharp : Bool} {D : ℤ} {L : Profile} {U : Entries}

def prices (s : Terms) (p : Plan) (sharp : Bool) : Fork.Prices :=
  let base : Excess.Prices := ⟨⟨⟨⟨⟨⟨p.live,0,p.links⟩,0,p.tens⟩,0⟩,0⟩,0,sharp⟩,p.energy⟩
  let init : Initial.Prices := ⟨⟨base,[]⟩,2*p.initialLink,[]⟩
  let five : Five.Prices := ⟨init,[⟨s.fiveM,p.five⟩]⟩
  let nine : Nine.Prices := ⟨five,[⟨(true,s.nineM),p.nine⟩]⟩
  let stage : Stage.Prices := ⟨nine,[⟨true,p.stage⟩]⟩
  let layer : Layers.Prices := ⟨stage,[⟨true,.crossing,p.layer⟩,⟨false,.crossing,s.lightCross⟩,
    ⟨false,.contacts s.lightM,p.light12⟩,⟨false,.contacts s.lightN,p.light13⟩,
    ⟨true,.contacts s.broadM,p.broad12⟩,⟨true,.contacts s.broadN,p.broad13⟩]⟩
  let pair : Shared.Prices := ⟨layer,[⟨.trigger true s.triggerM,p.trigger12⟩,
    ⟨.trigger true s.triggerN,p.trigger13⟩,⟨.crossing,p.shared⟩]⟩
  ⟨pair,[⟨.outside false true,p.exterior⟩,⟨.outside true true,p.outside⟩,⟨.deletion,p.high⟩]⟩

def full (s : Terms) (p : Plan) (b : Layers.Branch) (f : Fork.Support) (h a X : ℕ) : HostRule :=
  Bare.rule (s.prices p false) b f P (-20) h a X (p.rate+p.fringe) p.rate p.bare

def raw (s : Terms) (p : Plan) : HostRule := s.full p ⟨0,0⟩ ⟨true,true⟩ 0 0 0

def reduced (s : Terms) (p : Plan) : Offer :=
  {p.seed with b := {p.b with paid := p.b.paid - s.reserve}}

def rule (s : Terms) (p : Plan) : HostRule :=
  {s.raw p with reward := fun _ => (s.raw p).reward (s.reduced p)}

def target (s : Terms) (p : Plan) : ℤ := P.target p.b 94 35 (-20) + (s.raw p).bonus P

def ready (s : Terms) (p : Plan) :=
  p.l.d0 = 0 ∧ p.l.d1 = 0 ∧ (s.prices p false).required + s.reserve ≤ p.b.paid

instance (s : Terms) (p : Plan) : Decidable (s.ready p) := by unfold ready; infer_instance

def light (s : Terms) (p : Plan) : ℤ :=
  -2*(s.lightM:ℤ)*p.light12 - 2*s.lightN*p.light13 + 10*p.shared + 8*p.exterior + 10*s.lightCross

def broad (s : Terms) (p : Plan) : ℤ :=
  10*(p.layer:ℤ) - 2*s.broadM*p.broad12 - 2*s.broadN*p.broad13 +
    (16-2*(s.triggerM:ℤ))*p.trigger12 + (16-2*(s.triggerN:ℤ))*p.trigger13 + 8*p.outside

def adjusted (s : Terms) (p : Plan) (b : Layers.Branch) (h a X : ℕ) : HostRule :=
  {s.raw p with
    bonus := fun v => (s.raw p).bonus v + s.light p*b.light + s.broad p*b.broad +
      p.rate*((h:ℤ)+a) + p.fringe*h + (p.bare:ℤ)*X}

set_option maxHeartbeats 5000000 in
theorem reduce (s : Terms) (p : Plan) (hf : p.high = 0 ∨ f.high = true) :
    s.full p b f h a X = s.adjusted p b h a X := by
  unfold Terms.adjusted
  have bonus : (s.full p b f h a X).bonus = fun v => (s.raw p).bonus v + s.light p*b.light +
      s.broad p*b.broad + p.rate*((h:ℤ)+a) + p.fringe*h + (p.bare:ℤ)*X := by
    funext v
    simp only [Terms.light,Terms.broad,Terms.full,Terms.raw,Bare.rule,Bare.adjust,Eight.adjust,
      Fringe.adjust,Terms.prices,Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,
      Layers.Prices.combine,Fork.targets,Shared.targets,Layers.targets,Fork.target,Shared.target,
      Layers.target,Layers.coeff,Layers.Branch.count,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Bool.false_eq_true,if_false,if_true]
    rcases hf with h|h <;> simp [h,Fork.minimum] <;> ring
  have overflow : (s.full p b f h a X).overflow = (s.raw p).overflow := by
    funext e
    simp only [Terms.full,Terms.raw,Bare.rule,Bare.adjust,Eight.adjust,Fringe.adjust,Terms.prices,
      Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,Layers.Prices.combine,Fork.overflows,Fork.overflow,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    rcases hf with h|h <;> simp [h]
  dsimp only
  rw [← bonus,← overflow]
  rfl

theorem zero_rule (s : Terms) (p : Plan) (b : Layers.Branch) (f : Fork.Support) (sharp : Bool) :
    (s.prices p sharp).rule b f P (-20) = (s.prices p false).rule b f P (-20) := by
  simp only [Terms.prices,Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,
    Layers.Prices.combine,Stage.Prices.combine,Nine.Prices.combine,Five.Prices.combine,
    Initial.Prices.combine,Excess.Prices.rule,Excess.Prices.strong,Incidence.Prices.strong,
    TenCut.zero,Fork.Prices.reduced,Shared.Prices.reduced,Layers.Prices.reduced,
    Stage.Prices.reduced,Nine.Prices.reduced,Five.Prices.reduced,Initial.Prices.reduced,
    Initial.Prices.required]

theorem funding (s : Terms) (p : Plan) (r : s.ready p)
    (hf : p.high = 0 ∨ f.high = true)
    (profile : jointBare b f h a X 177 D L U sharp) :
    hostPaid 177 D L U (s.reduced p) (s.adjusted p b h a X) := by
  have budget : (s.prices p sharp).required ≤ (s.reduced p).b.paid :=
    Nat.le_sub_of_add_le r.2.2
  have step := bareFunding (s.reduced p) (s.prices p sharp) (p.rate+p.fringe) p.rate p.bare profile budget
  unfold Bare.rule at step
  rw [s.zero_rule p] at step
  rw [← s.reduce p hf]
  exact step

def direction (s : Terms) (p : Plan) : HostScalar.Direction := ⟨p.b,p.crossing,s.rule p,0⟩

open scoped Classical in
noncomputable def offer (s : Terms) (p : Plan) : Offer :=
  {p.seed with cost := fun x => if P.valid x ∧ p.active x then p.l.stay - p.cap x
    else HostScalar.cost P (s.direction p) 35 (-20) x}


#print axioms reduce
#print axioms funding
end Terms
end Erdos151.Cap21.Limit.Sorted
