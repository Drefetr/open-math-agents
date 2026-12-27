import ZPrices
import SecondProfile177

/-! Prices conditional on a first host and a second labelled host.
    Nonnegative premiums use their required masses. A signed price uses
    the exact mass of preliminary states strictly above the second. -/
namespace Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)
open ZCount (rule)

structure Premium where
  one : ℕ
  two : ℕ
  higher : ℤ

def Premium.pay (c : Premium) (z : CutRow) (v : State) (x : CutRow) (e B : ℤ) : ℤ :=
  (if First.matchesRow z x e B then (c.one:ℤ) else 0) +
  (if v.hit x e B then (c.two:ℤ) else 0) + (if v.score < 3*e+2*B then c.higher else 0)

def Premium.target (c : Premium) (z : CutRow) (v : State) : ℤ :=
  (c.one:ℤ) + (c.two + (if v.hit z z.excess z.b then (c.two:ℤ) else 0)) +
    (if v.score < initial z then c.higher else 0)

def Candidate (p : Model) (m : ℤ) (z : CutRow) (v : State) :=
  p.valid v.x ∧ v.x.live = true ∧ initial v.x ≤ initial z ∧
    0 ≤ v.e ∧ v.e ≤ v.x.excess ∧ v.x.h ≤ v.B ∧ v.B ≤ v.x.b ∧
    m ≤ p.height v.e v.B ∧ v.compatible z

structure Columns (z : CutRow) (v : State) (c : Premium) (p : Model) (a : Offer) (w : HostRule) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B + w.deletion true e +
      c.pay z v x e B ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m →
    pick p a m x false e B + w.deletion false e ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    ∀ u, Valid (m+2*p.width) x ((i:ℤ)+j) u →
    p.line a.b k true i + p.line a.b k true j + w.reward a x ((i:ℤ)+j) u ≤
      2*l.d1 + a.cost x
  strict : p.total l s k < p.target a.b s k m + w.bonus p + c.target z v

structure Fits (b : Branch) (f : Support) (h a X Z : ℕ) (z : CutRow) (v : State) (p : Model)
    (o : Offer) (w : Prices) (rate price fee tax : ℤ) (s k : ℕ) (m : ℤ)
    (l : Bounds) (c : Premium) : Prop
    extends Columns z v c p o (rule w b f p m h a X Z rate price fee tax) s k m l where
  funded : w.required ≤ o.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k < 2 then ZCount.Cell p s k m else
    ∀ b, b.valid k → ∀ f h a, Eight.valid s k b f h a → ∀ X ≤ Bare.ceiling p k,
      ∀ Z, ZCount.valid k f Z → ∀ z, First.Candidate p m z → ∀ v, Candidate p m z v →
        ∃ o w rate price fee tax l c, Fits b f h a X Z z v p o w rate price fee tax s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

theorem inherit_cell {p : Model} {s k : ℕ} {m : ℤ} (ok : ZCount.Cell p s k m) :
    Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i big
    rw [ZCount.Cell,if_neg (by omega)] at ok
    intro b hb f h a ha X hx Z hz u hu v _
    obtain ⟨o,w,r,j,d,t,l,c,fit⟩ := ok b hb f h a ha X hx Z hz u hu
    refine ⟨o,w,r,j,d,t,l,⟨c,0,0⟩,⟨fit.off,fit.stay,?_,fit.last,fit.idle,fit.pair,?_⟩,fit.funded⟩
    · intro x valid on cap e B lo hi left right hit
      simpa [Premium.pay] using fit.toColumns.pre_upper valid on cap lo hi left right hit
    · simpa [Premium.target] using fit.strict

#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.Second
