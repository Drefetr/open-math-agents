import LayerPrices

/-! Augment the exact layer prices with the trigger cut, an intermediate
    selector and the necessary size tests. All use one branch. -/
namespace Erdos151.PriceCheck.Paired.Live.Shared
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)
open Layers (Branch branches mem_branches pickRows)
open Nine (Selector selectedSize selectedExcess selectedBoundary)

/-- On a nonlive row between the two selections, pay the smaller
    of q−8 (inside) and g (outside) in the crossing test. -/
def middle : Selector := fun x d u =>
  pickRows false x d u || (pickRows true x d u && decide ((x.q:ℤ)-8 ≤ marked x d u.loss))

inductive Test where
  | trigger (wide : Bool) (threshold : ℕ)
  | crossing
  | mass (wide : Bool)
  | empty (wide : Bool)
  | difference

def share : Test → ℕ
  | .trigger .. => 2
  | .crossing => 1
  | _ => 0

def gain (b : Branch) (t : Test) (x : CutRow) (d : ℤ) (u : Label) : ℤ :=
  match t with
  | .trigger wide m => Layers.gain wide (.combined m) x d u
  | .crossing => 2*(selectedBoundary middle x d u + selectedExcess middle x d u)
  | .mass wide => selectedSize (pickRows wide) x d u
  | .empty wide => if b.count wide = 0 then -selectedSize (pickRows wide) x d u else 0
  | .difference => selectedSize (pickRows true) x d u - selectedSize (pickRows false) x d u

def overflow (t : Test) (e : ℤ) : ℤ :=
  match t with
  | .trigger _ m => 2*(max 0 (8+e-m)+max 0 (e-8))
  | .crossing => 2*max 0 (e-11)
  | _ => 0

def target (b : Branch) (t : Test) : ℤ :=
  match t with
  | .trigger wide m => (16-2*(m:ℤ)) * (b.count wide:ℤ)
  | .crossing => 10*(b.light:ℤ)
  | .mass wide => b.count wide
  | .empty _ => 0
  | .difference => (b.broad:ℤ)-b.light

structure Fee where
  test : Test
  rate : ℕ

def reserve (cs : List Fee) := (cs.map fun c => c.rate * share c.test).sum

def bonuses (b : Branch) (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain b c.test x d u).sum

def overflows (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*overflow c.test e).sum

def targets (b : Branch) (cs : List Fee) :=
  (cs.map fun c => (c.rate:ℤ)*target b c.test).sum

structure Prices where
  base : Layers.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (b : Branch) (r : Rule) : HostRule :=
  let h := w.base.combine b r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses b w.fees x d u,
    h.final, fun e => h.overflow e + overflows w.fees e, fun p => h.bonus p + targets b w.fees⟩

def Prices.rule (w : Prices) (b : Branch) (p : Model) (m : ℤ) : HostRule :=
  w.combine b (w.base.base.base.base.base.base.base.rule p m)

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

theorem lift {b : Branch} {p : Model} {a : Offer} {r : Layers.Prices} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : Layers.Fits b p a r s k m l) : Fits b p a ⟨r,[]⟩ s k m l := by
  have eq : (Prices.mk r []).rule b p m = r.rule b p m := by
    simp [Prices.rule,Prices.combine,Prices.reduced,Layers.Prices.rule,bonuses,overflows,targets,reserve]
  exact ⟨eq.symm ▸ h.toHostPriced,by simpa [Prices.required,reserve] using h.funded⟩

theorem Cell.branch {p : Model} {s k : ℕ} {m : ℤ} (h : Cell p s k m) (b : Branch) (v : b.valid k) :
    BranchClosed b p s k m := by
  rcases h with ⟨a,w,l,fit⟩|both
  · exact ⟨a,_,l,lift (Layers.lift fit)⟩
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

#print axioms Cell.branch
#print axioms credit
#print axioms lift
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Shared
