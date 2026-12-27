import StagePrices

/-! Branch once per obstructed cell. Shares of the slack price and
    overflow thresholds may vary, but all fees use the same branch. -/
namespace Erdos151.PriceCheck.Paired.Live.Split
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)

inductive Branch where
  | few
  | many
  deriving DecidableEq

def applies (b : Branch) (L : ℕ) : Prop :=
  match b with
  | .few => L ≤ 2
  | .many => 3 ≤ L

theorem dichotomy (L : ℕ) : ∃ b, applies b L := by
  by_cases h : L ≤ 2
  · exact ⟨.few,h⟩
  · exact ⟨.many,show 3 ≤ L by omega⟩

def gain (b : Branch) (x : CutRow) (d : ℤ) (u : Label) : ℤ :=
  match b with
  | .few => -2*Components.lost x d u
  | .many => 2*Components.boundary x d u

def overflow (b : Branch) (t : ℕ) (e : ℤ) : ℤ :=
  match b with
  | .few => 2*max 0 (8+e-t)
  | .many => 2*max 0 (e-11)

def target (b : Branch) (t : ℕ) : ℤ :=
  match b with
  | .few => -4*(t:ℤ)
  | .many => 30

structure Fee where
  threshold : ℕ
  rate : ℕ

def reserve (cs : List Fee) := (cs.map fun c => c.rate).sum

def bonuses (b : Branch) (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain b x d u).sum

def overflows (b : Branch) (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*overflow b c.threshold e).sum

def targets (b : Branch) (cs : List Fee) :=
  (cs.map fun c => (c.rate:ℤ)*target b c.threshold).sum

structure Prices where
  base : Stage.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (b : Branch) (r : Rule) : HostRule :=
  let h := w.base.combine r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses b w.fees x d u,
    h.final, fun e => h.overflow e + overflows b w.fees e, fun p => h.bonus p + targets b w.fees⟩

def Prices.rule (w : Prices) (b : Branch) (p : Model) (m : ℤ) : HostRule :=
  w.combine b (w.base.base.base.base.base.base.rule p m)

theorem credit {w : Prices} {a : Offer} (h : w.required ≤ a.b.paid) (v : ℤ) :
    w.base.required ≤ (w.reduced a).b.paid ∧
    ((w.reduced a).b.paid:ℤ)*v + (reserve w.fees:ℤ)*v = (a.b.paid:ℤ)*v := by
  unfold Prices.required at h
  simp only [Prices.reduced,Nat.cast_sub (show reserve w.fees ≤ a.b.paid by omega)]
  exact ⟨by omega,by ring⟩

structure Fits (b : Branch) (p : Model) (a : Offer) (w : Prices) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop
    extends HostPriced p a (w.rule b p m) s k m l where
  funded : w.required ≤ a.b.paid

def BranchClosed (b : Branch) (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  ∃ a w l, Fits b p a w s k m l

/-- A scalar certificate suffices. Only residual cells need two independent offers. -/
def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  (∃ a w l, Stage.Fits p a w s k m l) ∨ ∀ b, BranchClosed b p s k m

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

theorem lift {b : Branch} {p : Model} {a : Offer} {r : Stage.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Stage.Fits p a r s k m l) : Fits b p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule b p m = r.rule p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,Stage.Prices.rule,bonuses,overflows,targets,reserve]
  exact ⟨eq.symm ▸ h.toHostPriced,by simpa [Prices.required,reserve] using h.funded⟩

theorem Cell.branch {p : Model} {s k : ℕ} {m : ℤ} (h : Cell p s k m) (b : Branch) :
    BranchClosed b p s k m := by
  rcases h with ⟨a,w,l,fit⟩|both
  · exact ⟨a,_,l,lift fit⟩
  · exact both b

structure Direction where
  branch : Branch
  b : Bid
  crossing : ℕ
  rates : Prices

def Direction.scalar (a : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  ⟨a.b,a.crossing,a.rates.rule a.branch p m,a.rates.required⟩

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) :=
  HostScalar.accepts p (a.scalar p m) s k m

theorem sound {p : Model} {a : Direction} {s k : ℕ} {m : ℤ} (ok : accepts p a s k m) :
    Fits a.branch p (HostScalar.offer p (a.scalar p m) k m) a.rates s k m
      (HostScalar.price p (a.scalar p m) s k m) := by
  obtain ⟨fit,budget⟩ := HostScalar.sound (p:=p) (a:=a.scalar p m) (s:=s) (k:=k) (m:=m) rfl ok
  exact ⟨fit,budget⟩

#print axioms dichotomy
#print axioms Cell.branch
#print axioms credit
#print axioms lift
#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Split
