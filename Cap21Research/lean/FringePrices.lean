import FringeProfiles
import FirstPrices

/-! Price the exact broad-only count. The signed rate is independent
    of the nonnegative fees for the other tests. -/
namespace Erdos151.PriceCheck.Paired.Live.Fringe
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Fork (Support Prices fringe)
open Layers (Branch)

def valid (s k : ℕ) (b : Branch) (f : Support) (h : ℕ) :=
  f.fringe = decide (0 < h) ∧ floor b f ≤ h ∧ h ≤ s - (k+1)

instance (s k : ℕ) (b : Branch) (f : Support) (h : ℕ) :
    Decidable (valid s k b f h) := by unfold valid; infer_instance

theorem difference_le (b : Branch) (x : CutRow) (d : ℤ) (l : Label) :
    Shared.gain b .difference x d l ≤ fringe x d l := by
  simp only [Shared.gain,Nine.selectedSize,fringe]
  cases Layers.pickRows true x d l <;> cases Layers.pickRows false x d l <;> decide

def adjust (r : HostRule) (h : ℕ) (rate : ℤ) : HostRule :=
  {r with
    reward := fun a x d l => r.reward a x d l + rate * fringe x d l
    bonus := fun p => r.bonus p + rate * h}

structure Fits (b : Branch) (f : Support) (h : ℕ) (z : CutRow) (p : Model)
    (a : Offer) (w : Prices) (rate : ℤ) (s k : ℕ) (m : ℤ) (l : Bounds) (credit : ℕ) : Prop
    extends First.Columns z credit p a (adjust (w.rule b f p m) h rate) s k m l where
  funded : w.required ≤ a.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k = 0 then First.Cell p s k m else
    ∀ b, b.valid k → ∀ f h, valid s k b f h → ∀ z, First.Candidate p m z →
      ∃ a w rate l c, Fits b f h z p a w rate s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

variable {b : Branch} {f : Support} {z : CutRow} {p : Model} {a : Offer} {w : Prices}
    {s k : ℕ} {m : ℤ} {l : Bounds} {c : ℕ}

theorem lift (h : ℕ) (fit : First.Fits b f z p a w s k m l c) :
    Fits b f h z p a w 0 s k m l c := by
  have eq : adjust (w.rule b f p m) h 0 = w.rule b f p m := by simp [adjust]
  exact ⟨eq.symm ▸ fit.toColumns,fit.funded⟩

theorem inherit_cell (ok : First.Cell p s k m) : Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i pos
    rw [First.Cell,if_neg pos] at ok
    intro b hb f h _ z hz
    obtain ⟨_,_,_,_,fit⟩ := ok b hb f z hz
    exact ⟨_,_,_,_,_,lift h fit⟩

#print axioms difference_le
#print axioms lift
#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.Fringe
