import SevenSites

/-!
The two rows forced by a direct extension. No old anchor tests, exterior
rank bound or absence of independent transversals enters the main proof.
-/

namespace Erdos151.RamseyRelative.Direct
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components Site

variable {α : Type} {J : α → α → Prop} {d : Enumeration α}
    {P X X' Z Q B L : α → Prop} {R : Rows α} {C : Nat}

def outside (P X X' : α → Prop) (i : α) : Prop := P i ∧ ¬ X i ∧ ¬ X' i

/-- A genuine partition, even when the two rows originally overlapped. -/
def TwoColourable (J : α → α → Prop) (L : α → Prop) : Prop :=
  ∃ A B, Independent J A ∧ Independent J B ∧ Apart A B ∧ L = BothRows A B

theorem two_colour_union {Y V : α → Prop} (yi : Independent J Y) (vi : Independent J V) :
    TwoColourable J (BothRows Y V) := by
  refine ⟨Y, fun i => V i ∧ ¬ Y i, yi, fun i j hi hj => vi i j hi.1 hj.1,
    fun _ hy hv => hv.2 hy, ?_⟩
  funext i
  apply propext
  constructor
  · intro h
    by_cases hy : Y i
    · exact Or.inl hy
    · exact Or.inr ⟨h.resolve_left hy, hy⟩
  · exact fun h => h.elim Or.inl (fun hv => Or.inr hv.1)

structure Support (d : Enumeration α) (J : α → α → Prop)
    (P Z : α → Prop) (C : Nat) (L : α → Prop) : Prop where
  sub : Inside L Z
  bip : TwoColourable J L
  hit : Hits J d.card (C - 1) P L

def Large (d : Enumeration α) (J : α → α → Prop) (P Z : α → Prop) (C : Nat) : Prop :=
  ∀ L, Support d J P Z C L → 2 * (C - 3) ≤ d.card L

theorem rows_outside (h : Fits d J P C R) :
    Inside (BothRows (R y) (R v)) (outside P (R x) (R z)) := by
  intro i hi
  rcases hi with yi | vi
  · exact ⟨h.sub y i yi, h.legal.sep y x rfl i yi, h.legal.sep y z rfl i yi⟩
  · exact ⟨h.sub v i vi, h.legal.sep v x rfl i vi, h.legal.sep v z rfl i vi⟩

theorem rows_support (h : Fits d J P C R) :
    Support d J P (outside P (R x) (R z)) C (BothRows (R y) (R v)) :=
  ⟨rows_outside h, two_colour_union (h.legal.free y) (h.legal.free v), pair_hits_tops h⟩

theorem support_bound (h : Fits d J P C R) :
    d.card (BothRows (R y) (R v)) + 1 ≤ 2 * (C - 3) := by
  have hy := y_bound h
  have hv := v_bound h
  have hu := d.union_le (R y) (R v)
  have hc := row_degree h v
  rw [degree_v] at hc
  omega

theorem no_fit (big : Large d J P (outside P (R x) (R z)) C) :
    ¬ Fits d J P C R := by
  intro h
  exact Nat.not_lt_of_ge (big _ (rows_support h)) (support_bound h)

/-- Actual graph-level feasibility for prescribed (possibly edited) anchors.
The remaining five rows are completely free. -/
def Extension (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' : α → Prop) : Prop :=
  ∃ R : Rows α, R x = X ∧ R z = X' ∧ (∀ s, Inside (R s) P) ∧
    TriangleFreeOn (graph J R) (region P) ∧
    Capped (graph J R) (sites.sum d).card C (region P)

theorem no_extension (big : Large d J P (outside P X X') C) :
    ¬ Extension d J P C X X' := by
  rintro ⟨R, rfl, rfl, sub, tf, cap⟩
  exact no_fit big (fits_of_graph sub tf cap)

/-- First pin Q, exclude every point seeing both ends of an odd walk
on Q, then force the second family B. The two forced sets may overlap. -/
theorem force_both
    (pins : Witnesses J d.card (C - 1) P Z Q (fun _ => False))
    (rest : Witnesses J d.card (C - 1) P Z B (Excluded J Q))
    (h : Support d J P Z C L) : Inside (BothRows Q B) L := by
  obtain ⟨A, D, ai, di, _, eq⟩ := h.bip
  subst L
  have cov := force_points pins h.hit h.sub (fun _ _ bad => bad)
  have avoid := blocked_points_avoided cov ai di
  have second := force_points rest h.hit h.sub avoid
  exact fun i hi => hi.elim (cov i) (second i)

theorem large_of_witnesses
    (pins : Witnesses J d.card (C - 1) P Z Q (fun _ => False))
    (rest : Witnesses J d.card (C - 1) P Z B (Excluded J Q))
    (size : 2 * (C - 3) ≤ d.card (BothRows Q B)) :
    Large d J P Z C :=
  fun _ h => Nat.le_trans size (d.mono _ _ (force_both pins rest h))

theorem witness_obstruction
    (pins : Witnesses J d.card (C - 1) P (outside P X X') Q (fun _ => False))
    (rest : Witnesses J d.card (C - 1) P (outside P X X') B (Excluded J Q))
    (size : 2 * (C - 3) ≤ d.card (BothRows Q B)) :
    ¬ Extension d J P C X X' :=
  no_extension (large_of_witnesses pins rest size)

end Erdos151.RamseyRelative.Direct
