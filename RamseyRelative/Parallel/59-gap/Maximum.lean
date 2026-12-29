import Four

/-! Ramsey maxima for enumerated finite triangle-free graphs. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.Triple

def Realized (q n : Nat) : Prop :=
  ∃ (α : Type) (d : Enumeration α) (Q : α → α → Prop), Good d q Q ∧ d.card allV = n

def Maximum (q n : Nat) : Prop :=
  Realized q n ∧ ∀ m, Realized q m → m ≤ n

/-- The empty graph works even for cap zero. -/
theorem realized_zero (q : Nat) : Realized q 0 := by
  let d : Enumeration Empty := ⟨[], by decide, fun x => nomatch x⟩
  refine ⟨Empty, d, fun _ _ => False,
    ⟨⟨fun _ _ h => h, fun _ h => h⟩, fun _ _ _ _ _ _ h => h.elim, ?_⟩, rfl⟩
  exact fun _ _ _ => Nat.zero_le _

/-- On a subset T, a closed neighbourhood costs at most q+1, and
    outside it the cap decreases since the centre can be appended. -/
private theorem subset_upper {α : Type} {d : Enumeration α} {Q : α → α → Prop}
    (g : Host Q) (tf : TriangleFreeOn Q allV)
    (q : Nat) (T : α → Prop) (cap : Capped Q d.card q T) :
    2 * d.card T ≤ q * (q+3) := by
  induction q generalizing T with
  | zero =>
    have empty (x : α) (hx : T x) : False := by
      let E : α → Prop := fun _ => False
      have bd := cap (DegreeThree.Insert x E)
        (by rintro _ (rfl | h); exact hx; exact h.elim)
        (by rintro _ _ (rfl | h) (rfl | k) <;> first | exact g.irr _ | contradiction)
      rw [d.counts x E (by exact fun h => h)] at bd
      omega
    have bd := cap T (fun _ h => h) (fun x _ hx => (empty x hx).elim)
    omega
  | succ q ih =>
    by_cases ex : ∃ x, T x
    · obtain ⟨x, hx⟩ := ex
      let N : α → Prop := fun y => T y ∧ Q x y
      let C := DegreeThree.Insert x N
      let R : α → Prop := fun y => T y ∧ ¬ C y
      have neighbours := cap N (fun _ h => h.1)
        (fun y z hy hz yz => tf x y z trivial trivial trivial hy.2 yz (g.symm _ _ hz.2))
      have count : d.card C = d.card N + 1 := d.counts x N (fun h => g.irr x h.2)
      have residual : Capped Q d.card q R := by
        intro I sub ind
        have bound := cap (DegreeThree.Insert x I)
          (by rintro y (rfl | hy); exact hx; exact (sub y hy).1)
          (ind_insert g.symm x (g.irr x) ind
            (fun y hy xy => (sub y hy).2 (.inr ⟨(sub y hy).1, xy⟩)))
        rw [d.counts x I (fun h => (sub x h).2 (.inl rfl))] at bound
        omega
      have cover : d.card T ≤ d.card C + d.card R := by
        refine Nat.le_trans (d.mono T _ ?_) (d.union_le C R)
        intro y hy
        by_cases cy : C y
        · exact .inl cy
        · exact .inr ⟨hy, cy⟩
      have small := ih R residual
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul] at small ⊢
      omega
    · have bd := cap T (fun _ h => h) (fun x _ hx => (ex ⟨x, hx⟩).elim)
      simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul]
      omega

theorem order_upper {q n : Nat} (h : Realized q n) : 2*n ≤ q*(q+3) := by
  obtain ⟨α, d, Q, good, rfl⟩ := h
  exact subset_upper good.1 good.2.1 q allV good.2.2

private theorem bounded_max (P : Nat → Prop) (zero : P 0) (b : Nat)
    (upper : ∀ m, P m → m ≤ b) : ∃ n, P n ∧ ∀ m, P m → m ≤ n := by
  induction b with
  | zero => exact ⟨0, zero, upper⟩
  | succ b ih =>
    by_cases top : P (b+1)
    · exact ⟨b+1, top, upper⟩
    · apply ih
      intro m hm
      have le := upper m hm
      have ne : m ≠ b+1 := fun e => top (e ▸ hm)
      omega

theorem maximum_exists (q : Nat) : ∃ n, Maximum q n := by
  apply bounded_max (Realized q) (realized_zero q) (q*(q+3))
  intro m hm
  have h := order_upper hm
  omega

noncomputable def M (q : Nat) : Nat := Classical.choose (maximum_exists q)

theorem maximum (q : Nat) : Maximum q (M q) := Classical.choose_spec (maximum_exists q)

end Erdos151.RamseyRelative.Gap
