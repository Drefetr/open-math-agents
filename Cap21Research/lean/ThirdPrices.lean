import SecondPrices
import ThirdProfile177

/-! Condition a price on the first three whole preliminary states.
    The third state has a nonnegative premium and an independent signed
    rate for the exact mass of strictly higher scores. -/
namespace Erdos151.PriceCheck.Paired.Live.Third
open Second (State)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)
open ZCount (rule)

structure Premium where
  base : Second.Premium
  three : ℕ
  high : ℤ

def Premium.pay (c : Premium) (z : CutRow) (v u : State) (x : CutRow) (e B : ℤ) : ℤ :=
  c.base.pay z v x e B + (if u.hit x e B then (c.three:ℤ) else 0) +
    (if u.score < 3*e+2*B then c.high else 0)

def Premium.target (c : Premium) (z : CutRow) (v u : State) : ℤ :=
  c.base.target z v + c.three * copies z v u + c.high * higher z v u

def Candidate (p : Model) (m : ℤ) (z : CutRow) (v u : State) :=
  p.valid u.x ∧ u.x.live = true ∧ initial u.x ≤ initial z ∧
    0 ≤ u.e ∧ u.e ≤ u.x.excess ∧ u.x.h ≤ u.B ∧ u.B ≤ u.x.b ∧
    m ≤ p.height u.e u.B ∧ compatible z v u

structure Columns (z : CutRow) (v u : State) (c : Premium) (p : Model) (a : Offer) (w : HostRule) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B + w.deletion true e +
      c.pay z v u x e B ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m →
    pick p a m x false e B + w.deletion false e ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    ∀ u, Valid (m+2*p.width) x ((i:ℤ)+j) u →
    p.line a.b k true i + p.line a.b k true j + w.reward a x ((i:ℤ)+j) u ≤
      2*l.d1 + a.cost x
  strict : p.total l s k < p.target a.b s k m + w.bonus p + c.target z v u

structure Fits (b : Branch) (f : Support) (h a X Z : ℕ) (z : CutRow) (v u : State) (p : Model)
    (o : Offer) (w : Prices) (rate price fee tax : ℤ) (s k : ℕ) (m : ℤ)
    (l : Bounds) (c : Premium) : Prop
    extends Columns z v u c p o (rule w b f p m h a X Z rate price fee tax) s k m l where
  funded : w.required ≤ o.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k < 3 then Second.Cell p s k m else
    ∀ b, b.valid k → ∀ f h a, Eight.valid s k b f h a → ∀ X ≤ Bare.ceiling p k,
      ∀ Z, ZCount.valid k f Z → ∀ z, First.Candidate p m z → ∀ v, Second.Candidate p m z v →
        ∀ u, Candidate p m z v u →
        ∃ o w rate price fee tax l c, Fits b f h a X Z z v u p o w rate price fee tax s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

theorem inherit_cell {p : Model} {s k : ℕ} {m : ℤ} (ok : Second.Cell p s k m) :
    Cell p s k m := by
  unfold Cell
  split
  · exact ok
  · rename_i big
    rw [Second.Cell,if_neg (by omega)] at ok
    intro b hb f h a ha X hx Z hz u hu v hv i _
    obtain ⟨o,w,r,j,d,t,l,c,fit⟩ := ok b hb f h a ha X hx Z hz u hu v hv
    refine ⟨o,w,r,j,d,t,l,⟨c,0,0⟩,⟨fit.off,fit.stay,?_,fit.last,fit.idle,fit.pair,?_⟩,fit.funded⟩
    · intro x valid on cap e B lo hi left right hit
      simpa [Premium.pay] using fit.pre x valid on cap e B lo hi left right hit
    · simpa [Premium.target] using fit.strict

#print axioms inherit_cell
end Erdos151.PriceCheck.Paired.Live.Third
