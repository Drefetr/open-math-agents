import FirstPrices
import ForkTerminal

/-! Use the first row guaranteed by Ready. The discount is used once
    even if the maximizing type appears at several deletion times. -/
namespace Erdos151.PriceCheck.Paired.Live.First
open Finset Erdos151.Adaptive
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds)
open Fork (Support Prices)
open Layers (Branch)

variable {p : Model} {t : Trial p.n} {k s : ℕ} {m : ℤ}

structure AtStart (t : Trial p.n) (z : CutRow) : Prop where
  present : ∃ i ∈ t.pre, t.row i = z ∧ t.e i = z.excess ∧ t.B i = z.b
  maximum : ∀ i, (t.row i).live = true → Trial.initial (t.row i) ≤ Trial.initial z

/-- Peak and row assumptions are the ones required for all preliminary
    columns. The proof uses no assumption about uniqueness of the maximum. -/
theorem select (ready : t.Ready s k) (pos : 0 < k)
    (valid : ∀ i, p.valid (t.row i))
    (early : ∀ i ∈ t.pre, m ≤ p.height (t.e i) (t.B i))
    (cell : Cell p s k m) (b : Branch) (hb : b.valid k) (f : Support) :
    ∃ z, AtStart (p:=p) t z ∧ ∃ a w l c, Fits b f z p a w s k m l c := by
  obtain ⟨i,hi,e,B,maxi⟩ := ready.first pos
  refine ⟨t.row i,⟨⟨i,hi,rfl,e,B⟩,maxi⟩,?_⟩
  rw [Cell,if_neg (Nat.ne_of_gt pos)] at cell
  exact cell b hb f _ ⟨valid i,(ready.before i hi).1,by rw [← e,← B]; exact early i hi⟩

variable {b : Branch} {f : Support} {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {c : ℕ}

theorem columns_sum {rule : HostRule} (ready : t.Ready s k) (start : AtStart (p:=p) t z)
    (valid : ∀ i, p.valid (t.row i))
    (labels : ∀ i ∈ t.pre, 0 ≤ t.e i ∧ t.e i ≤ (t.row i).excess ∧
      (t.row i).h ≤ t.B i ∧ t.B i ≤ (t.row i).b ∧ m ≤ p.height (t.e i) (t.B i))
    (fit : Columns z c p a rule s k m l) :
    (∑ i ∈ t.pre, (pick p a m (t.row i) true (t.e i) (t.B i) +
      rule.deletion true (t.e i))) + c ≤ (k:ℤ)*l.pre := by
  obtain ⟨i,hi,r,e,B⟩ := start.present
  let g := fun j => pick p a m (t.row j) true (t.e j) (t.B j) +
    rule.deletion true (t.e j)
  have one : g i + c ≤ l.pre := by simp only [g,r,e,B]; exact fit.first
  have le : (∑ j ∈ t.pre.erase i, g j) ≤ ∑ _j ∈ t.pre.erase i, l.pre := by
    refine sum_le_sum fun j hj => ?_
    have mem := (mem_erase.mp hj).2
    have on := (ready.before j mem).1
    obtain ⟨lo,hi,left,right,hit⟩ := labels j mem
    exact fit.pre _ (valid j) on (start.maximum j on) _ _ lo hi left right hit
  have bound := add_le_add le one
  rw [← add_assoc,sum_erase_add _ _ hi,sum_erase_add _ _ hi,sum_const,nsmul_eq_mul,ready.erased] at bound
  exact bound

theorem first_sum (ready : t.Ready s k) (start : AtStart (p:=p) t z)
    (valid : ∀ i, p.valid (t.row i))
    (labels : ∀ i ∈ t.pre, 0 ≤ t.e i ∧ t.e i ≤ (t.row i).excess ∧
      (t.row i).h ≤ t.B i ∧ t.B i ≤ (t.row i).b ∧ m ≤ p.height (t.e i) (t.B i))
    (fit : Fits b f z p a w s k m l c) :
    (∑ i ∈ t.pre, (pick p a m (t.row i) true (t.e i) (t.B i) +
      (w.rule b f p m).deletion true (t.e i))) + c ≤ (k:ℤ)*l.pre := by
  exact columns_sum ready start valid labels fit.toColumns

#print axioms columns_sum
#print axioms select
#print axioms first_sum
end Erdos151.PriceCheck.Paired.Live.First
