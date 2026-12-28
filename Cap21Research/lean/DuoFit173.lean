import NestedRate
import NestedOffer
import DownRun174

namespace Erdos151.Cap21.Nested.Duo
open Reach (width gap cost off budget links)
open Priority (stay selected)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)

structure Fits (a : Offer) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  funded : a.dir.penalty ≤ 2*a.dir.b.paid
  off : ∀ x, ValidRow x → x.live = false → off a.dir s x + bonus a x ≤ l.idle
  stay : ∀ x, ValidRow x → x.live = true → a.window.allows x → ∀ B : ℤ, (x.h:ℤ) ≤ B → B ≤ x.b → stay a.dir m x B + bonus a x + Reach.cost a.dir x B ≤ l.stay
  pre : ∀ x, ValidRow x → x.live = true → a.window.allows x → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ 2*e+B → ∀ bad, selected a.dir m x true bad e B + bonus a x - a.dir.toDirection.fee x ≤ l.pre
  last : ∀ x, ValidRow x → x.live = true → a.window.allows x → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → 2*e+B = m → selected a.dir m x false false e B + bonus a x + endGain a x - a.dir.toDirection.fee x ≤ l.last
  idle : ∀ d : ℕ, d ≤ 21 → line a.dir.b a.fine k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ B : ℤ, ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ width x B →
    line a.dir.b a.fine k true i + line a.dir.b a.fine k true j ≤
      2*l.d1 + Reach.cost a.dir x B + (a.dir.penalty:ℤ)*gap x B ((i:ℤ)+j)
  strict : total l s k < target a s k m

def Wins (s k : ℕ) (m : ℤ) (r : Region) : Prop :=
  ∃ (a : Offer) (l : Bounds), a.window = r ∧ Fits a s k m l

def Row (s k : ℕ) := ∀ m : ℤ, 2 ≤ m → m ≤ 26 → ∀ t, Possible s k t →
    ∃ (a : Offer) (l : Bounds), a.window.matches s k t ∧ Fits a s k m l

def Covered : Prop := ∀ s k : ℕ, 20+k ≤ s → s ≤ 173 → 44 ≤ s → Row s k

end Erdos151.Cap21.Nested.Duo
