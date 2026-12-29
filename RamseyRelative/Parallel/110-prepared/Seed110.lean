import Certify110

/-! Prepare the actual six-site witnesses from the two constructions of 59.
    To keep the spare anchors, take the full right block first, then restrict
    its matching indices only. -/
namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration)
open Erdos151.RamseyRelative.Gap Erdos151.RamseyRelative.Four
open Forest86

variable {p q n m k j : Nat}

/-- On the old labels the pointwise trace of all six sites must have
    one of the specified zone types. -/
private def trace6 : Port → Zone → Bool
  | .a => R false
  | .b => S false
  | .c => L false
  | .d => D false
  | .e => L true
  | .f => D true

private theorem old_trace (B : Block q n j) (W : Witness B) (y : B.V) :
    ∃ z : Zone, ∀ t, rows B.K B.U W.z W.w t y ↔ trace6 t z = true := by
  have sep := (triangle_iff.mp B.good.2.1).2.2.2 false true (by decide)
  by_cases hl : B.U false y
  · have hd : ¬ B.U true y := sep y hl
    exact ⟨.l, by intro t; cases t <;> simp [rows, outer, hl, hd] <;> decide⟩
  by_cases hd : B.U true y
  · exact ⟨.d, by intro t; cases t <;> simp [rows, outer, hl, hd] <;> decide⟩
  by_cases hr : B.K W.z y
  · have hs : ¬ B.K W.w y := fun h => W.sep y ⟨hr, hl, hd⟩ ⟨h, hl, hd⟩
    exact ⟨.r, by intro t; cases t <;> simp [rows, outer, hl, hd, hr, hs] <;> decide⟩
  by_cases hs : B.K W.w y
  · exact ⟨.s, by intro t; cases t <;> simp [rows, outer, hl, hd, hr, hs] <;> decide⟩
  exact ⟨.other, by intro t; cases t <;> simp [rows, outer, hl, hd, hr, hs] <;> decide⟩

private theorem matched_trace (A : Block p m k) (B : Block q n k) (W : Witness B)
    (x : A.V) :
    ∃ z : Zone, ∀ t, leftRow A B W t x ↔ trace6 t z = true := by
  have sep := (triangle_iff.mp A.good.2.1).2.2.2 false true (by decide)
  have off (v : B.V) (b : Bool) (hx : A.U b x) : ¬ redirect A B v x := by
    rintro ⟨i, rfl, _⟩
    exact A.free i b hx
  by_cases hh : A.U false x
  · have hk : ¬ A.U true x := sep x hh
    have hu := off W.w false hh
    have hv := off W.z false hh
    exact ⟨.h, by intro t; cases t <;> simp [leftRow, hh, hk, hu, hv] <;> decide⟩
  by_cases hk : A.U true x
  · have hu := off W.w true hk
    have hv := off W.z true hk
    exact ⟨.k, by intro t; cases t <;> simp [leftRow, hh, hk, hu, hv] <;> decide⟩
  by_cases hu : redirect A B W.w x
  · have hv : ¬ redirect A B W.z x := by
      obtain ⟨i, hx, hi⟩ := hu
      rintro ⟨a, hy, ha⟩
      obtain rfl := A.inj (hy.trans hx.symm)
      exact W.sep _ ha hi
    exact ⟨.u, by intro t; cases t <;> simp [leftRow, hh, hk, hu, hv] <;> decide⟩
  by_cases hv : redirect A B W.z x
  · exact ⟨.v, by intro t; cases t <;> simp [leftRow, hh, hk, hu, hv] <;> decide⟩
  exact ⟨.other, by intro t; cases t <;> simp [leftRow, hh, hk, hu, hv] <;> decide⟩

private def end6 : EndV → Port
  | .inl false => .c
  | .inl true => .d
  | .inr false => .e
  | .inr true => .f

private def ext6 {α : Type} : Sum α Bool → Sum α Port :=
  Sum.elim Sum.inl (fun b => .inr (if b then .b else .a))

/-- Re-expose 23 and 45, with 0 and 1 as the new special vertices.
    The old vertices may have arbitrary edges allowed by the cap and shape. -/
private theorem package6 {α ι : Type} {K : α → α → Prop} {d : Enumeration α}
    {U : Port → α → Prop}
    (g : Good (d.sum sites) q (graph K link U)) (order : (d.sum sites).card allV = n)
    (classify : ∀ y, ∃ z : Zone, ∀ t, U t y ↔ trace6 t z = true)
    (e : Enumeration ι) (x : ι → α) (budget : e.card allV + 2 = q)
    (inj : Function.Injective x) (ind : ∀ i j, ¬ K (x i) (x j))
    (free : ∀ i, ¬ U .c (x i) ∧ ¬ U .d (x i) ∧ ¬ U .e (x i) ∧ ¬ U .f (x i)) :
    Prepared q n := by
  let z : Sum α Bool → Zone := Sum.elim (fun y => Classical.choose (classify y))
    (fun b => if b then .t1 else .t0)
  have spec (y : α) (t : Port) : U t y ↔ trace6 t (z (.inl y)) = true :=
    Classical.choose_spec (classify y) t
  refine certify (by omega) g order (d.sum ends) ext6 (fun i => .inr (end6 i))
    z ?_ ?_ ?_ ?_ (.inr false) (.inr true) rfl rfl ?_ ?_ e (by omega)
    (fun i => .inl (x i)) (fun _ _ h => inj (Sum.inl.inj h)) ind ?_
  · rintro ((a|(_|_))|((_|_)|(_|_))) ((b|(_|_))|((_|_)|(_|_))) h <;>
      simp [ext6, end6] at h ⊢ <;> assumption
  · rw [← order, Enumeration.card_sum, Enumeration.card_sum, Enumeration.card_sum]
    change d.card allV + ends.card allV + endEnum.card allV = d.card allV + sites.card allV
    rw [card_labels ends, card_labels endEnum, card_labels sites]
    rfl
  · rintro ((_|_)|(_|_)) ((_|_)|(_|_)) <;> simp [graph, end6, endEdge, link, edge, pair]
  · rintro i (y|b)
    · rcases i with ((_|_)|(_|_)) <;> exact spec y _
    · rcases i with ((_|_)|(_|_)) <;> cases b <;>
        simp [graph, ext6, end6, z, endRows, endRow, link, edge] <;> decide
  · rintro (y|b)
    · rw [show (Sum.inl y : Sum α Bool) = .inr true ↔ False by simp, false_or]
      exact spec y .a
    · cases b <;> simp [graph, ext6, z, link, edge] <;> decide
  · rintro (y|b)
    · rw [show (Sum.inl y : Sum α Bool) = .inr false ↔ False by simp, false_or]
      exact spec y .b
    · cases b <;> simp [graph, ext6, z, link, edge] <;> decide
  · intro i j' b
    cases j' <;> cases b
    · exact fun h => (free i).1 ((spec _ .c).mpr h)
    · exact fun h => (free i).2.1 ((spec _ .d).mpr h)
    · exact fun h => (free i).2.2.1 ((spec _ .e).mpr h)
    · exact fun h => (free i).2.2.2 ((spec _ .f).mpr h)

private def limit (B : Block q n j) (le : k ≤ j) : Block q n k where
  V := B.V
  d := B.d
  K := B.K
  U := B.U
  good := B.good
  size := B.size
  x i := B.x (Fin.castLE le i)
  inj _ _ h := Fin.ext (congrArg (@Fin.val j) (B.inj h))
  ind _ _ := B.ind _ _
  free _ := B.free _

/-- Merge while matching only the first k of the j right anchors.
    The new matching vertices and *all j* right anchors supply the next list. -/
theorem single_blocks (A : Block p m k) (B : Block q n j) (W : Witness B)
    (le : k ≤ j) (budget : k+j+2 = p+q) :
    Prepared (p+q) (m+n+k+2) := by
  let C := limit B le
  let T : Witness C := ⟨W.z, W.w, W.hz, W.hw, W.sep⟩
  let x : Sum (Fin k) (Fin j) → FloorV A C :=
    Sum.elim Sum.inr (fun i => .inl (.inr (B.x i)))
  refine package6 (merge_good A C T) (merge_order A C) ?_
    ((indices k).sum (indices j)) x ?_ ?_ ?_ ?_
  · rintro ((a|b)|i)
    · exact matched_trace A C T a
    · exact old_trace C T b
    · exact ⟨.other, by intro t; change False ↔ _; cases t <;> decide⟩
  · rw [Enumeration.card_sum]
    change (indices k).card allV + (indices j).card allV + 2 = _
    rwa [card_indices, card_indices]
  · rintro (i|i) (j'|j') h
    · exact congrArg Sum.inl (Sum.inr.inj h)
    · contradiction
    · contradiction
    · exact congrArg Sum.inr (B.inj (Sum.inr.inj (Sum.inl.inj h)))
  · rintro (i|i) (j'|j')
    · exact fun h => h
    · exact B.ind (Fin.castLE le i) j'
    · exact B.ind (Fin.castLE le j') i
    · exact B.ind i j'
  · rintro (i|i)
    · exact ⟨fun h => h, fun h => h, fun h => h, fun h => h⟩
    · exact ⟨B.free i false, B.free i true, B.free i false, B.free i true⟩

theorem promote_block (B : Block q n k) (W : Witness B) (full : k+1 = q) :
    Prepared (q+1) (n+4) := by
  refine package6 (four_more B.good W.hz W.hw W.sep) ?_ (old_trace B W)
    (indices k) B.x ?_ B.inj B.ind ?_
  · rw [Erdos151.RamseyRelative.Four.order, B.size]
  · rw [card_indices, ← full]
  · exact fun i => ⟨B.free i false, B.free i true, B.free i false, B.free i true⟩

theorem prepared_promote (hp : 3 ≤ p) : Prepared (p+1) (M p + 4) := by
  obtain ⟨B, ⟨W⟩⟩ := second_block hp (Nat.le_refl (p-1))
  exact promote_block B W (by omega)

theorem prepared_single_ordered (hp : 1 ≤ p) (hle : p ≤ q) (hq : 3 ≤ q) :
    Prepared (p+q) (M p + M q + p + 1) := by
  obtain ⟨A⟩ := first_block hp (Nat.le_refl (p-1))
  obtain ⟨B, ⟨W⟩⟩ := second_block hq (Nat.le_refl (q-1))
  have h := single_blocks A B W (by omega) (by omega)
  rwa [show M p + M q + (p-1) + 2 = M p + M q + p + 1 by omega] at h

theorem prepared_single (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Prepared (p+q) (M p + M q + min p q + 1) := by
  rcases Nat.le_total p q with le | le
  · rw [Nat.min_eq_left le]
    exact prepared_single_ordered (by omega) le hq
  · rw [Nat.min_eq_right le, Nat.add_comm p q, Nat.add_comm (M p) (M q)]
    exact prepared_single_ordered (by omega) le hp

end Prepared110
