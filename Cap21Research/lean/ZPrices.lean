import BarePrices

/-! A signed price on the exact number of deletions with excess ≥ 12.
    The additional reward applies to every deletion, including the last.
    The existing budget and first-column test are unchanged. -/
namespace Erdos151.PriceCheck.Paired.Live.ZCount
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Fork (Support Prices)
open Layers (Branch)

def valid (k : ℕ) (f : Support) (Z : ℕ) : Prop :=
  Z ≤ k+1 ∧ if f.high then 0 < Z else Z = 0

instance (k : ℕ) (f : Support) (Z : ℕ) : Decidable (valid k f Z) := by
  unfold valid
  infer_instance

def least (f : Support) : ℕ := if f.high then 1 else 0

theorem least_valid (k : ℕ) (f : Support) : valid k f (least f) := by
  unfold valid least
  split <;> omega

def adjust (r : HostRule) (Z : ℕ) (tax : ℤ) : HostRule :=
  {r with
    overflow := fun e => r.overflow e + tax * Fork.high e
    bonus := fun p => r.bonus p + tax * Z}

def rule (w : Prices) (b : Branch) (f : Support) (p : Model) (m : ℤ)
    (h a X Z : ℕ) (rate price fee tax : ℤ) :=
  adjust (Bare.rule w b f p m h a X rate price fee) Z tax

structure Fits (b : Branch) (f : Support) (h a X Z : ℕ) (z : CutRow) (p : Model)
    (o : Offer) (w : Prices) (rate price fee tax : ℤ) (s k : ℕ) (m : ℤ)
    (l : Bounds) (credit : ℕ) : Prop
    extends First.Columns z credit p o (rule w b f p m h a X Z rate price fee tax) s k m l where
  funded : w.required ≤ o.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k = 0 then Bare.Cell p s k m else
    ∀ b, b.valid k → ∀ f h a, Eight.valid s k b f h a → ∀ X ≤ Bare.ceiling p k,
      ∀ Z, valid k f Z → ∀ z, First.Candidate p m z →
        ∃ o w rate price fee tax l c, Fits b f h a X Z z p o w rate price fee tax s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

variable {b : Branch} {f : Support} {z : CutRow} {p : Model} {o : Offer} {w : Prices}
    {s k h a X : ℕ} {m rate price fee : ℤ} {l : Bounds} {c : ℕ}

theorem lift (Z : ℕ) (fit : Bare.Fits b f h a X z p o w rate price fee s k m l c) :
    Fits b f h a X Z z p o w rate price fee 0 s k m l c := by
  have eq (r : HostRule) : adjust r Z 0 = r := by simp [adjust]
  exact ⟨by rw [rule,eq]; exact fit.toColumns,fit.funded⟩

theorem inherit_cell (ok : Bare.Cell p s k m) : Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i pos
    rw [Bare.Cell,if_neg pos] at ok
    intro b hb f h a va X hx Z _ z hz
    obtain ⟨_,_,_,_,_,_,_,fit⟩ := ok b hb f h a va X hx z hz
    exact ⟨_,_,_,_,_,_,_,_,lift Z fit⟩

#print axioms least_valid
#print axioms lift
#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.ZCount
