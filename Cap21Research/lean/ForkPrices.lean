import SharedPrices

/-! Two independent integer support tests. A positive branch buys a
    lower bound of one, a zero branch penalises the forbidden rows.
    All four choices keep the original pair of layer counts fixed. -/
namespace Erdos151.PriceCheck.Paired.Live.Fork
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)
open Layers (Branch branches mem_branches pickRows)

structure Support where
  fringe : Bool
  high : Bool
  deriving DecidableEq

def choices : List Support :=
  [⟨false,false⟩,⟨false,true⟩,⟨true,false⟩,⟨true,true⟩]

theorem mem_choices (f : Support) : f ∈ choices := by
  obtain ⟨a,b⟩ := f
  cases a <;> cases b <;> decide

def fringe (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  if pickRows true x d l && !(pickRows false x d l) then 1 else 0

def high (e : ℤ) : ℤ := if 12 ≤ e then 1 else 0

def passes (flag : Bool) (D mass : ℤ) := if flag then D ≤ mass else mass = 0
instance (flag : Bool) (D mass : ℤ) : Decidable (passes flag D mass) := by
  unfold passes
  infer_instance

/-- If g > q−4, including an optional nonlive vertex reduces its
    contribution from g to 2q−g−8 and cannot reduce the layer count. -/
def pick (wide extend : Bool) : Nine.Selector := fun x d l =>
  pickRows wide x d l ||
    (extend && decide (l.onSet = 0 ∧ (x.q:ℤ)-4 < marked x d l.loss))

inductive Test where
  | survivor
  | deletion
  | outside (wide extend : Bool)
  | delayed (wide : Bool) (m : ℕ)

def share : Test → ℕ
  | .delayed .. => 1
  | _ => 0

def sign (flag : Bool) : ℤ := if flag then 1 else -1
def minimum (flag : Bool) : ℤ := if flag then 1 else 0

theorem pays {flag : Bool} {D mass : ℤ} (ok : passes flag D mass) :
    D*minimum flag ≤ sign flag * mass := by
  cases flag <;> simp [passes,sign,minimum] at ok ⊢ <;> omega

open Nine (selectedLoss selectedExcess selectedBoundary)

def gain (f : Support) (t : Test) (x : CutRow) (d : ℤ) (l : Label) : ℤ :=
  match t with
  | .survivor => sign f.fringe * fringe x d l
  | .deletion => 0
  | .outside w ext =>
    let p := pick w ext
    selectedLoss p x d l + selectedBoundary p x d l + selectedExcess p x d l
  | .delayed w _ =>
    let p := pickRows w
    selectedBoundary p x d l + selectedExcess p x d l - selectedLoss p x d l

def overflow (f : Support) (t : Test) (e : ℤ) : ℤ :=
  match t with
  | .deletion => sign f.high * high e
  | .delayed _ m => 2*max 0 (8+e-m)
  | _ => 0

def target (b : Branch) (f : Support) (t : Test) : ℤ :=
  match t with
  | .survivor => minimum f.fringe
  | .deletion => minimum f.high
  | .outside w _ => 8*(b.count w:ℤ)
  | .delayed w m => (8-2*(m:ℤ))*(b.count w:ℤ)

structure Fee where
  test : Test
  rate : ℕ

def reserve (cs : List Fee) := (cs.map fun c => c.rate * share c.test).sum

def bonuses (f : Support) (cs : List Fee) (x : CutRow) (d : ℤ) (u : Label) :=
  (cs.map fun c => (c.rate:ℤ)*gain f c.test x d u).sum

def overflows (f : Support) (cs : List Fee) (e : ℤ) :=
  (cs.map fun c => (c.rate:ℤ)*overflow f c.test e).sum

def targets (b : Branch) (f : Support) (cs : List Fee) :=
  (cs.map fun c => (c.rate:ℤ)*target b f c.test).sum

structure Prices where
  base : Shared.Prices
  fees : List Fee

def Prices.required (w : Prices) := w.base.required + reserve w.fees

def Prices.reduced (w : Prices) (a : Offer) : Offer :=
  {a with b := {a.b with paid := a.b.paid - reserve w.fees}}

def Prices.combine (w : Prices) (b : Branch) (f : Support) (r : Rule) : HostRule :=
  let h := w.base.combine b r
  ⟨fun a x d u => h.reward (w.reduced a) x d u + bonuses f w.fees x d u,
    h.final, fun e => h.overflow e + overflows f w.fees e, fun p => h.bonus p + targets b f w.fees⟩

def Prices.rule (w : Prices) (b : Branch) (f : Support) (p : Model) (m : ℤ) : HostRule :=
  w.combine b f (w.base.base.base.base.base.base.base.base.rule p m)

theorem credit {w : Prices} {a : Offer} (h : w.required ≤ a.b.paid) (v : ℤ) :
    w.base.required ≤ (w.reduced a).b.paid ∧
    ((w.reduced a).b.paid:ℤ)*v + (reserve w.fees:ℤ)*v = (a.b.paid:ℤ)*v := by
  unfold Prices.required at h
  simp only [Prices.reduced,Nat.cast_sub (show reserve w.fees ≤ a.b.paid by omega)]
  exact ⟨by omega,by ring⟩

structure Fits (b : Branch) (f : Support) (p : Model) (a : Offer) (w : Prices)
    (s k : ℕ) (m : ℤ) (l : Bounds) : Prop extends HostPriced p a (w.rule b f p m) s k m l where
  funded : w.required ≤ a.b.paid

def Closed (b : Branch) (f : Support) (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  ∃ a w l, Fits b f p a w s k m l

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  ∀ b, b.valid k → ∀ f, Closed b f p s k m

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

theorem lift {b : Branch} {f : Support} {p : Model} {a : Offer} {w : Shared.Prices}
    {s k : ℕ} {m : ℤ} {l : Bounds} (h : Shared.Fits b p a w s k m l) :
    Fits b f p a ⟨w,[]⟩ s k m l := by
  have eq : (Prices.mk w []).rule b f p m = w.rule b p m := by
    simp [Prices.rule,Prices.combine,Shared.Prices.rule,Prices.reduced,reserve,bonuses,targets,overflows]
  exact ⟨eq.symm ▸ h.toHostPriced,by simpa [Prices.required,reserve] using h.funded⟩

theorem inherit_cell {p : Model} {s k : ℕ} {m : ℤ} (h : Shared.Cell p s k m) :
    Cell p s k m := by
  intro b hb f
  obtain ⟨a,w,l,fit⟩ := h.branch b hb
  exact ⟨a,_,l,lift fit⟩

structure Direction where
  branch : Branch
  support : Support
  b : Bid
  crossing : ℕ
  rates : Prices

def Direction.scalar (a : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  ⟨a.b,a.crossing,a.rates.rule a.branch a.support p m,a.rates.required⟩

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) :=
  HostScalar.accepts p (a.scalar p m) s k m

theorem sound {p : Model} {a : Direction} {s k : ℕ} {m : ℤ} (ok : accepts p a s k m) :
    Fits a.branch a.support p (HostScalar.offer p (a.scalar p m) k m) a.rates s k m
      (HostScalar.price p (a.scalar p m) s k m) := by
  obtain ⟨fit,budget⟩ := HostScalar.sound (p:=p) (a:=a.scalar p m) (s:=s) (k:=k) (m:=m) rfl ok
  exact ⟨fit,budget⟩

def checkCell (p : Model) (scalar : List Stage.Direction) (old : List Shared.Direction)
    (ds : List Direction) (s k : ℕ) (m : ℤ) :=
  scalar.any (fun a => Stage.accepts p a s k m) ||
    (branches k).all fun b =>
      old.any (fun d => decide (d.branch = b) && Shared.accepts p d s k m) ||
      choices.all fun f => ds.any fun d =>
        decide (d.branch = b ∧ d.support = f) && accepts p d s k m

theorem checkCell_sound {p : Model} {scalar : List Stage.Direction} {old : List Shared.Direction}
    {ds : List Direction} {s k : ℕ} {m : ℤ} (ok : checkCell p scalar old ds s k m) :
    Cell p s k m := by
  rcases Bool.or_eq_true_iff.mp ok with sc|all
  · obtain ⟨a,_,h⟩ := List.any_eq_true.mp sc
    exact inherit_cell (.inl ⟨_,_,_,Stage.sound (a:=a) h⟩)
  intro b hb f
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp all b (mem_branches.mpr hb)) with prior|both
  · obtain ⟨d,_,hd⟩ := List.any_eq_true.mp prior
    obtain ⟨same,h⟩ := Bool.and_eq_true_iff.mp hd
    rw [← of_decide_eq_true same]
    exact ⟨_,_,_,lift (Shared.sound (a:=d) h)⟩
  obtain ⟨d,_,hd⟩ := List.any_eq_true.mp (List.all_eq_true.mp both f (mem_choices f))
  obtain ⟨same,h⟩ := Bool.and_eq_true_iff.mp hd
  obtain ⟨rfl,rfl⟩ := of_decide_eq_true same
  exact ⟨_,_,_,sound (a:=d) h⟩

#print axioms mem_choices
#print axioms pays
#print axioms credit
#print axioms lift
#print axioms inherit_cell
#print axioms sound
#print axioms checkCell_sound
end Erdos151.PriceCheck.Paired.Live.Fork
