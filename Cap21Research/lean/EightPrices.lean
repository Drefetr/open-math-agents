import EightProfiles
import FringePrices

/-! Two exact disjoint counts. The prices have independent signs and
    both are chosen after observing the first host. -/
namespace Erdos151.PriceCheck.Paired.Live.Eight
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Fork (Support Prices)
open Layers (Branch)

def valid (s k : ℕ) (b : Branch) (f : Support) (h a : ℕ) :=
  Fringe.valid s k b f h ∧ b.light ≤ a ∧ (b.light = 0 ↔ a = 0) ∧ h+a ≤ s-(k+1)

instance (s k : ℕ) (b : Branch) (f : Support) (h a : ℕ) :
    Decidable (valid s k b f h a) := by unfold valid; infer_instance

theorem disjoint (x : CutRow) (d : ℤ) (u : Label) :
    Fork.fringe x d u + indicator x d u ≤ 1 := by
  simp only [Fork.fringe,indicator,Nine.selectedSize]
  cases Layers.pickRows true x d u <;> cases Layers.pickRows false x d u <;> decide

def adjust (r : HostRule) (a : ℕ) (price : ℤ) : HostRule :=
  {r with
    reward := fun o x d u => r.reward o x d u + price * indicator x d u
    bonus := fun p => r.bonus p + price * a}

structure Fits (b : Branch) (f : Support) (h a : ℕ) (z : CutRow) (p : Model)
    (o : Offer) (w : Prices) (rate price : ℤ) (s k : ℕ) (m : ℤ) (l : Bounds) (credit : ℕ) : Prop
    extends First.Columns z credit p o (adjust (Fringe.adjust (w.rule b f p m) h rate) a price) s k m l where
  funded : w.required ≤ o.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k = 0 then Fringe.Cell p s k m else
    ∀ b, b.valid k → ∀ f h a, valid s k b f h a → ∀ z, First.Candidate p m z →
      ∃ o w rate price l c, Fits b f h a z p o w rate price s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

variable {b : Branch} {f : Support} {z : CutRow} {p : Model} {o : Offer} {w : Prices}
    {s k h : ℕ} {m rate : ℤ} {l : Bounds} {c : ℕ}

theorem lift (a : ℕ) (fit : Fringe.Fits b f h z p o w rate s k m l c) :
    Fits b f h a z p o w rate 0 s k m l c := by
  have eq (r : HostRule) : adjust r a 0 = r := by simp [adjust]
  exact ⟨by rw [eq]; exact fit.toColumns,fit.funded⟩

theorem inherit_cell (ok : Fringe.Cell p s k m) : Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i pos
    rw [Fringe.Cell,if_neg pos] at ok
    intro b hb f h a va z hz
    obtain ⟨_,_,_,_,_,fit⟩ := ok b hb f h va.1 z hz
    exact ⟨_,_,_,_,_,_,lift a fit⟩

#print axioms disjoint
#print axioms lift
#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.Eight
