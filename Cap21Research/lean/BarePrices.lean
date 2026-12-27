import EightPrices

/-! Price the actual number of bare edges between deletions and
    surviving active vertices. The signed rate is independent of
    the nonnegative budget already charged by the live checker. -/
namespace Erdos151.PriceCheck.Paired.Live.Bare
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Fork (Support Prices)
open Layers (Branch)

def ceiling (p : Model) (k : ℕ) := (k+1)*(p.C-8)

def adjust (r : HostRule) (X : ℕ) (fee : ℤ) : HostRule :=
  {r with
    reward := fun o x d u => r.reward o x d u + fee * u.loss
    bonus := fun p => r.bonus p + fee * X}

def rule (w : Prices) (b : Branch) (f : Support) (p : Model) (m : ℤ)
    (h a X : ℕ) (rate price fee : ℤ) :=
  adjust (Eight.adjust (Fringe.adjust (w.rule b f p m) h rate) a price) X fee

structure Fits (b : Branch) (f : Support) (h a X : ℕ) (z : CutRow) (p : Model)
    (o : Offer) (w : Prices) (rate price fee : ℤ) (s k : ℕ) (m : ℤ) (l : Bounds) (credit : ℕ) : Prop
    extends First.Columns z credit p o (rule w b f p m h a X rate price fee) s k m l where
  funded : w.required ≤ o.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k = 0 then Eight.Cell p s k m else
    ∀ b, b.valid k → ∀ f h a, Eight.valid s k b f h a → ∀ X ≤ ceiling p k,
      ∀ z, First.Candidate p m z →
        ∃ o w rate price fee l c, Fits b f h a X z p o w rate price fee s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

variable {b : Branch} {f : Support} {z : CutRow} {p : Model} {o : Offer} {w : Prices}
    {s k h a : ℕ} {m rate price : ℤ} {l : Bounds} {c : ℕ}

theorem lift (X : ℕ) (fit : Eight.Fits b f h a z p o w rate price s k m l c) :
    Fits b f h a X z p o w rate price 0 s k m l c := by
  have eq (r : HostRule) : adjust r X 0 = r := by simp [adjust]
  exact ⟨by rw [rule,eq]; exact fit.toColumns,fit.funded⟩

theorem inherit_cell (ok : Eight.Cell p s k m) : Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i pos
    rw [Eight.Cell,if_neg pos] at ok
    intro b hb f h a va X _ z hz
    obtain ⟨_,_,_,_,_,_,fit⟩ := ok b hb f h a va z hz
    exact ⟨_,_,_,_,_,_,_,lift X fit⟩

#print axioms lift
#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.Bare
