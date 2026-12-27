import FirstProfiles

/-! Condition the host inequalities on one first row z. The ordinary
    preliminary maximum remains available for all subsequent deletions.
    Only one copy of the exact first column earns the credit. -/
namespace Erdos151.PriceCheck.Paired.Live.First
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.Cap19 (Bounds)
open Layers (Branch)
open Fork (Support Prices)

def Candidate (p : Model) (m : ℤ) (z : CutRow) :=
  p.valid z ∧ z.live = true ∧ m ≤ p.height z.excess z.b

structure Columns (z : CutRow) (credit : ℕ) (p : Model) (a : Offer) (w : HostRule) (s k : ℕ) (m : ℤ) (l : Bounds) : Prop where
  off : ∀ x, p.valid x → x.live = false → p.host a.b s x ≤ l.idle
  stay : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → p.stay a.b m x + a.cost x ≤ l.stay
  pre : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → m ≤ p.height e B → pick p a m x true e B + w.deletion true e ≤ l.pre
  last : ∀ x, p.valid x → x.live = true → initial x ≤ initial z → ∀ e B : ℤ, 0 ≤ e → e ≤ x.excess →
    (x.h:ℤ) ≤ B → B ≤ x.b → p.height e B ≤ m →
    pick p a m x false e B + w.deletion false e ≤ l.last
  idle : ∀ d : ℕ, d ≤ p.C → p.line a.b k false d ≤ l.d0
  pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ p.C → j ≤ p.C → (i:ℤ)+j ≤ x.width →
    ∀ u, Valid (m+2*p.width) x ((i:ℤ)+j) u →
    p.line a.b k true i + p.line a.b k true j + w.reward a x ((i:ℤ)+j) u ≤
      2*l.d1 + a.cost x
  first : pick p a m z true z.excess z.b + w.deletion true z.excess + credit ≤ l.pre
  strict : p.total l s k < p.target a.b s k m + w.bonus p + credit

structure Fits (b : Branch) (f : Support) (z : CutRow) (p : Model) (a : Offer) (w : Prices)
    (s k : ℕ) (m : ℤ) (l : Bounds) (credit : ℕ) : Prop extends
    Columns z credit p a (w.rule b f p m) s k m l where
  funded : w.required ≤ a.b.paid

def Cell (p : Model) (s k : ℕ) (m : ℤ) : Prop :=
  if k = 0 then Fork.Cell p s k m else
    ∀ b, b.valid k → ∀ f z, Candidate p m z → ∃ a w l c, Fits b f z p a w s k m l c

def Covered (p : Model) : Prop := ∀ s k : ℕ, p.q+k ≤ s → s ≤ p.n →
    ∀ m : ℤ, p.lo ≤ m → m ≤ p.hi → Cell p s k m

variable {b : Branch} {f : Support} {z : CutRow} {p : Model} {a : Offer} {w : Prices}
    {s k : ℕ} {m : ℤ} {l : Bounds} {c : ℕ}

theorem lift (h : Fork.Fits b f p a w s k m l) (valid : Candidate p m z) :
    Fits b f z p a w s k m l 0 := by
  refine ⟨⟨h.off,fun x v on _ => h.stay x v on,fun x v on _ => h.pre x v on,
    fun x v on _ => h.last x v on,h.idle,h.pair,?_,by simpa using h.strict⟩,h.funded⟩
  obtain ⟨ok,on,hit⟩ := valid
  have lo : 0 ≤ z.excess := by
    have := ok.2.2.2.2 on
    simp [CutRow.excess,on]
    omega
  have left : (z.h:ℤ) ≤ z.b := Int.ofNat_le.mpr (Nat.sub_le _ _)
  simpa using h.pre z ok on z.excess z.b lo le_rfl left le_rfl hit

theorem inherit_cell (h : Fork.Cell p s k m) : Cell p s k m := by
  unfold Cell
  split
  · exact h
  intro b hb f z valid
  obtain ⟨_,_,_,fit⟩ := h b hb f
  exact ⟨_,_,_,_,lift fit valid⟩

theorem Columns.pre_upper {r : HostRule} (h : Columns z c p a r s k m l)
    {x : CutRow} (v : p.valid x) (on : x.live = true) (cap : initial x ≤ initial z)
    {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess) (left : x.h ≤ B) (right : B ≤ x.b)
    (hit : m ≤ p.height e B) :
    pick p a m x true e B + r.deletion true e +
      (if matchesRow z x e B then (c:ℤ) else 0) ≤ l.pre := by
  split
  · rename_i r
    obtain ⟨hx,rfl,rfl⟩ := r
    rw [← same_iff.mp hx]
    exact h.first
  · rw [add_zero]
    exact h.pre x v on cap e B lo hi left right hit

theorem pre_bound (h : Fits b f z p a w s k m l c)
    {x : CutRow} (v : p.valid x) (on : x.live = true) (cap : initial x ≤ initial z)
    {e B : ℤ} (lo : 0 ≤ e) (hi : e ≤ x.excess) (left : x.h ≤ B) (right : B ≤ x.b)
    (hit : m ≤ p.height e B) :
    pick p a m x true e B + (w.rule b f p m).deletion true e +
      (if matchesRow z x e B then (c:ℤ) else 0) ≤ l.pre := by
  exact h.toColumns.pre_upper v on cap lo hi left right hit

#print axioms Columns.pre_upper
#print axioms lift
#print axioms inherit_cell
#print axioms pre_bound
end Erdos151.PriceCheck.Paired.Live.First
