import StagePrices

import LayerProjection

/-! Exact integer layers. Each price may use either selection and
    any threshold. The pair of counts is fixed before pricing. -/
namespace Erdos151.PriceCheck.Paired.Live.Layers
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)

open Nine (Selector selectedLoss selectedExcess selectedBoundary)

/-- First count the nonlive q = 8 survivors, then the nonlive g ≤ 8 survivors. -/
structure Branch where
  light : ℕ
  broad : ℕ
  deriving DecidableEq

def Branch.valid (b : Branch) (k : ℕ) := b.light ≤ b.broad ∧ b.broad ≤ k+1

def branches (k : ℕ) : List Branch :=
  (List.range (k+2)).flatMap fun j => (List.range (j+1)).map fun i => ⟨i,j⟩

theorem mem_branches {k : ℕ} {b : Branch} : b ∈ branches k ↔ b.valid k := by
  obtain ⟨i,j⟩ := b
  simp [branches,Branch.valid]
  omega

def pickRows (wide : Bool) : Selector :=
  if wide then Stage.chosen true else fun x _ l => decide (Components.light x l)

def Branch.count (b : Branch) (wide : Bool) := if wide then b.broad else b.light

inductive Test where
  | crossing
  | contacts (threshold : ℕ)
  | combined (threshold : ℕ)

def share : Test → ℕ
  | .combined _ => 2
  | _ => 1

def gain (wide : Bool) (test : Test) (x : CutRow) (d : ℤ) (u : Label) : ℤ :=
  let f := pickRows wide
  let S := selectedExcess f x d u
  let F := selectedLoss f x d u
  let B := selectedBoundary f x d u
  match test with
  | .crossing => 2*(B+S)
  | .contacts _ => 2*(S-F)
  | .combined _ => 2*(B+S-F)

def overflow (test : Test) (e : ℤ) : ℤ :=
  match test with
  | .crossing => 2*max 0 (e-11)
  | .contacts t => 2*max 0 (8+e-t)
  | .combined t => 2*(max 0 (8+e-t)+max 0 (e-11))

def coeff : Test → ℤ
  | .crossing => 10
  | .contacts t => -2*(t:ℤ)
  | .combined t => 10-2*(t:ℤ)

def target (b : Branch) (wide : Bool) (test : Test) :=
  coeff test * (b.count wide:ℤ)

structure Fee where
  wide : Bool
  test : Test
  rate : ℕ

def reserve (cs : List Fee) := (cs.map fun c => c.rate * share c.test).sum

def bonuses (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain c.wide c.test x d u).sum

def overflows (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*overflow c.test e).sum

def targets (b : Branch) (cs : List Fee) :=
  (cs.map fun c => (c.rate:ℤ)*target b c.wide c.test).sum

structure Prices where
  base : Stage.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (b : Branch) (r : Rule) : HostRule :=
  let h := w.base.combine r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses w.fees x d u,
    h.final, fun e => h.overflow e + overflows w.fees e, fun p => h.bonus p + targets b w.fees⟩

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

/-- A scalar certificate suffices. Only residual cells need an offer per admissible pair. -/
def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  (∃ a w l, Stage.Fits p a w s k m l) ∨ ∀ b, b.valid k → BranchClosed b p s k m

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

theorem lift {b : Branch} {p : Model} {a : Offer} {r : Stage.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Stage.Fits p a r s k m l) : Fits b p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule b p m = r.rule p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,Stage.Prices.rule,bonuses,overflows,targets,reserve]
  exact ⟨eq.symm ▸ h.toHostPriced,by simpa [Prices.required,reserve] using h.funded⟩

theorem Cell.branch {p : Model} {s k : ℕ} {m : ℤ} (h : Cell p s k m) (b : Branch) (v : b.valid k) :
    BranchClosed b p s k m := by
  rcases h with ⟨a,w,l,fit⟩|both
  · exact ⟨a,_,l,lift fit⟩
  · exact both b v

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

/-- The scalar test short-circuits the count enumeration. -/
def checkCell (p : Model) (scalar : List Stage.Direction) (ds : List Direction)
    (s k : ℕ) (m : ℤ) : Bool :=
  scalar.any (fun a => Stage.accepts p a s k m) ||
    (branches k).all fun b => ds.any fun d => decide (d.branch = b) && accepts p d s k m

theorem checkCell_sound {p : Model} {scalar : List Stage.Direction} {ds : List Direction}
    {s k : ℕ} {m : ℤ} (ok : checkCell p scalar ds s k m) : Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with old|all
  · obtain ⟨a,_,h⟩ := List.any_eq_true.mp old
    exact Or.inl ⟨_,_,_,Stage.sound (a:=a) h⟩
  · right
    intro b hb
    obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp all b (mem_branches.mpr hb))
    obtain ⟨same,h⟩ := Bool.and_eq_true_iff.mp hd
    rw [← of_decide_eq_true same]
    exact ⟨_,_,_,sound (a:=d) h⟩

#print axioms mem_branches
#print axioms Cell.branch
#print axioms credit
#print axioms lift
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Layers
