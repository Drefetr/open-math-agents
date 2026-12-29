import Init

/-!
Three-copy row constraints, independent of the site construction.
The first equivalence concerns literal incidence. It makes no assertion
about graph safety when covered points can have marked spokes.
-/
namespace Erdos151.RamseyRelative.Owners97

abbrev Copy := Fin 3

def Major (p : Copy → Prop) := ∃ a b, a ≠ b ∧ p a ∧ p b

theorem major_meet {p q : Copy → Prop} (hp : Major p) (hq : Major q) :
    ∃ a, p a ∧ q a := by
  have three : ∀ a b c d : Copy, a ≠ b → c ≠ d →
      a = c ∨ a = d ∨ b = c ∨ b = d := by decide +kernel
  obtain ⟨a, b, ab, pa, pb⟩ := hp
  obtain ⟨c, d, cd, qc, qd⟩ := hq
  rcases three a b c d ab cd with h|h|h|h
  · exact ⟨a, pa, h.symm ▸ qc⟩
  · exact ⟨a, pa, h.symm ▸ qd⟩
  · exact ⟨b, pb, h.symm ▸ qc⟩
  · exact ⟨b, pb, h.symm ▸ qd⟩

theorem major_miss {p : Copy → Prop} (hp : ¬ Major p) :
    Major (fun a => ¬ p a) := by
  by_cases p0 : p 0
  · exact ⟨1, 2, by decide, fun p1 => hp ⟨0, 1, by decide, p0, p1⟩,
        fun p2 => hp ⟨0, 2, by decide, p0, p2⟩⟩
  by_cases p1 : p 1
  · exact ⟨0, 2, by decide, p0, fun p2 => hp ⟨1, 2, by decide, p1, p2⟩⟩
  exact ⟨0, 1, by decide, p0, p1⟩

theorem major_cover {p q : Copy → Prop} (h : ∀ a, p a ∨ q a) :
    Major p ∨ Major q := by
  by_cases hp : Major p
  · exact Or.inl hp
  obtain ⟨a, b, ne, na, nb⟩ := major_miss hp
  exact Or.inr ⟨a, b, ne, (h a).resolve_left na, (h b).resolve_left nb⟩

theorem major_separate {p q : Copy → Prop} {f : Copy → Copy}
    (inj : Function.Injective f) (h : ∀ a, p a → ¬ q (f a)) :
    Major p → ¬ Major q := by
  rintro ⟨a, b, ne, pa, pb⟩ hq
  have n : Major (fun c => ¬ q c) :=
    ⟨f a, f b, fun e => ne (inj e), h a pa, h b pb⟩
  obtain ⟨_, yes, no⟩ := major_meet hq n
  exact no yes

theorem major_compatible {p q : Copy → Prop} {f : Copy → Copy}
    (h : ∀ a b, f a ≠ b → p a ∨ q b) : Major p ∨ Major q := by
  by_cases hp : Major p
  · exact Or.inl hp
  right
  apply Classical.byContradiction
  intro hq
  obtain ⟨a, _, _, na, _⟩ := major_miss hp
  obtain ⟨b, c, ne, nb, nc⟩ := major_miss hq
  by_cases e : f a = b
  · exact nc ((h a c (fun eq => ne (e.symm.trans eq))).resolve_left na)
  exact nb ((h a b e).resolve_left na)

variable {I V : Type}

-- For all links take fixed = edge. For final marks take fixed to be
-- the old edges in triangles on T. New witnesses are included below.
structure Data (I V : Type) where
  contact : I → V → Prop
  bare : I → V → Prop
  edge : V → V → Prop
  fixed : V → V → Prop
  adj : I → I → Prop
  mate : I → I → Copy → Copy
  inj : ∀ i j, i ≠ j → Function.Injective (mate i j)

abbrev Rows (I V : Type) := I → Copy → V → Prop
abbrev Owners (I V : Type) := I → V → Prop

def repeatRows (o : Owners I V) : Rows I V := fun i _ x => o i x
def roundRows (r : Rows I V) : Owners I V := fun i x => Major (fun a => r i a x)

def Active (s : Data I V) (r : Rows I V) (u v : V) :=
  s.edge u v ∧ (s.fixed u v ∨ ∃ i a, r i a u ∧ r i a v)

structure Feasible (s : Data I V) (r : Rows I V) : Prop where
  sub : ∀ i a x, r i a x → s.contact i x
  keep : ∀ i a x, s.bare i x → r i a x
  sep : ∀ i j, i ≠ j → ∀ a x, r i a x → ¬ r j (s.mate i j a) x
  cover : ∀ i u v, s.contact i u → s.contact i v →
    Active s r u v → ∀ a, r i a u ∨ r i a v
  pair : ∀ i j x, s.adj i j → s.contact i x → s.contact j x →
    ∀ a b, s.mate i j a ≠ b → r i a x ∨ r j b x

structure Assigned (s : Data I V) (o : Owners I V) : Prop where
  sub : ∀ i x, o i x → s.contact i x
  keep : ∀ i x, s.bare i x → o i x
  sep : ∀ i j, i ≠ j → ∀ x, o i x → ¬ o j x
  cover : ∀ i u v, s.contact i u → s.contact i v →
    Active s (repeatRows o) u v → o i u ∨ o i v
  pair : ∀ i j x, s.adj i j → s.contact i x → s.contact j x → o i x ∨ o j x

variable {s : Data I V} {r : Rows I V} {o : Owners I V}

theorem active_shrinks {u v : V} (h : Active s (repeatRows (roundRows r)) u v) :
    Active s r u v := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with old | ⟨i, _, hu, hv⟩
  · exact Or.inl old
  obtain ⟨a, ua, va⟩ := major_meet hu hv
  exact Or.inr ⟨i, a, ua, va⟩

theorem round_feasible (h : Feasible s r) : Assigned s (roundRows r) where
  sub := by
    rintro i x ⟨a, _, _, ha, _⟩
    exact h.sub i a x ha
  keep := fun i x hx => ⟨0, 1, by decide, h.keep i 0 x hx, h.keep i 1 x hx⟩
  sep := fun i j ne x => major_separate (s.inj i j ne) (fun a => h.sep i j ne a x)
  cover := fun i u v iu iv e => major_cover (h.cover i u v iu iv (active_shrinks e))
  pair := fun i j x ij ix jx => major_compatible (h.pair i j x ij ix jx)

theorem repeat_assigned (h : Assigned s o) : Feasible s (repeatRows o) where
  sub := fun i _ x => h.sub i x
  keep := fun i _ x => h.keep i x
  sep := fun i j ne _ x => h.sep i j ne x
  cover := fun i u v iu iv e _ => h.cover i u v iu iv e
  pair := fun i j x ij ix jx _ _ _ => h.pair i j x ij ix jx

theorem owners_iff (s : Data I V) : (∃ r, Feasible s r) ↔ ∃ o, Assigned s o :=
  ⟨fun ⟨_, h⟩ => ⟨_, round_feasible h⟩, fun ⟨_, h⟩ => ⟨_, repeat_assigned h⟩⟩

#print axioms active_shrinks
#print axioms round_feasible
#print axioms repeat_assigned
#print axioms owners_iff

/-! Spoke scores are 0 for absent, 1 for marked and 2 for bare.
Use the same copy order at every point of one group. -/
abbrev Scores := Copy → Nat

def total (p : Scores) := p 0 + p 1 + p 2

-- Compare total, then the first two entries in base three.
def key (p : Scores) := 9 * total p + 3 * p 0 + p 1

def uniform (p : Scores) := if key p < 31 then 0 else if key p = 31 then 1 else 2

variable {p q : Scores}

theorem positive_major (b : ∀ a, p a ≤ 2) (h : 3 ≤ total p) :
    Major (fun a => 0 < p a) := by
  apply Classical.byContradiction
  intro n
  have h01 : ¬ (0 < p 0 ∧ 0 < p 1) := fun t => n ⟨0, 1, by decide, t.1, t.2⟩
  have h02 : ¬ (0 < p 0 ∧ 0 < p 2) := fun t => n ⟨0, 2, by decide, t.1, t.2⟩
  have h12 : ¬ (0 < p 1 ∧ 0 < p 2) := fun t => n ⟨1, 2, by decide, t.1, t.2⟩
  have := b 0
  have := b 1
  have := b 2
  unfold total at h
  omega

theorem no_two_high {f : Copy → Copy} (inj : Function.Injective f)
    (bp : ∀ a, p a ≤ 2) (bq : ∀ a, q a ≤ 2)
    (sep : ∀ a, 0 < p a → ¬ 0 < q (f a)) :
    3 ≤ total p → ¬ 3 ≤ total q :=
  fun hp hq => major_separate inj sep (positive_major bp hp) (positive_major bq hq)

theorem uniform_positive (b : ∀ a, p a ≤ 2) (h : 0 < uniform p) :
    3 ≤ total p := by
  have := b 0
  have := b 1
  unfold uniform key at h
  split at h <;> omega

theorem uniform_separate {f : Copy → Copy} (inj : Function.Injective f)
    (bp : ∀ a, p a ≤ 2) (bq : ∀ a, q a ≤ 2)
    (sep : ∀ a, 0 < p a → ¬ 0 < q (f a)) :
    0 < uniform p → ¬ 0 < uniform q :=
  fun hp hq => no_two_high inj bp bq sep (uniform_positive bp hp) (uniform_positive bq hq)

/-- A marked spoke after rounding was marked at every copy before it. -/
theorem uniform_marked (b : ∀ a, p a ≤ 2) (h : uniform p = 1) :
    ∀ a, p a = 1 := by
  have k : key p = 31 := by
    unfold uniform at h
    split at h
    · contradiction
    split at h
    · assumption
    contradiction
  have := b 0
  have := b 1
  have := b 2
  unfold key total at k
  intro a
  have cases3 : ∀ i : Copy, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  rcases cases3 a with rfl|rfl|rfl <;> omega

theorem uniform_link_le (h : ∀ a, p a + q a ≤ 2) :
    uniform p + uniform q ≤ 2 := by
  have := h 0
  have := h 1
  have := h 2
  have k : key p + key q ≤ 62 := by unfold key total; omega
  unfold uniform
  repeat' split
  all_goals omega

theorem uniform_link_eq (h : ∀ a, p a + q a = 2) :
    uniform p + uniform q = 2 := by
  have := h 0
  have := h 1
  have := h 2
  have k : key p + key q = 62 := by unfold key total; omega
  unfold uniform
  repeat' split
  all_goals omega

/-- Every link witnessed after rounding was witnessed at every copy before it. -/
theorem uniform_witness (h : ∀ a, p a + q a ≤ 2)
    (hp : 0 < uniform p) (hq : 0 < uniform q) :
    ∀ a, p a = 1 ∧ q a = 1 := by
  have := uniform_link_le h
  exact fun a => ⟨uniform_marked (fun i => by have := h i; omega) (by omega) a,
    uniform_marked (fun i => by have := h i; omega) (by omega) a⟩

theorem uniform_bare (h : Major (fun a => p a = 2)) : uniform p = 2 := by
  have four : 4 ≤ total p := by
    obtain ⟨a, b, ne, ha, hb⟩ := h
    have cases3 : ∀ i : Copy, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    unfold total
    rcases cases3 a with rfl|rfl|rfl <;> rcases cases3 b with rfl|rfl|rfl <;> first | contradiction | omega
  unfold uniform key
  split <;> try split
  all_goals omega

theorem uniform_compatible {f : Copy → Copy}
    (h : ∀ a b, f a ≠ b → p a = 2 ∨ q b = 2) :
    uniform p = 2 ∨ uniform q = 2 := by
  rcases major_compatible (p := fun a => p a = 2) (q := fun b => q b = 2) h with l|r
  · exact Or.inl (uniform_bare l)
  exact Or.inr (uniform_bare r)

#print axioms no_two_high
#print axioms uniform_separate
#print axioms uniform_marked
#print axioms uniform_link_le
#print axioms uniform_link_eq
#print axioms uniform_witness
#print axioms uniform_compatible

/-! The score rule with exact marks. The link inequality forces positive
neighbours of one copy to score 1. The witness field gives the converse. -/
abbrev Table (I V : Type) := I → V → Scores

def present (t : Table I V) : Rows I V := fun i a x => 0 < t i x a
def rounded (t : Table I V) : Table I V := fun i x _ => uniform (t i x)

structure Scored (s : Data I V) (t : Table I V) : Prop where
  bound : ∀ i x a, t i x a ≤ 2
  sub : ∀ i x a, 0 < t i x a → s.contact i x
  keep : ∀ i x, s.bare i x → ∀ a, t i x a = 2
  sep : ∀ i j, i ≠ j → ∀ x a, 0 < t i x a → ¬ 0 < t j x (s.mate i j a)
  link : ∀ i u v, s.edge u v → ∀ a, t i u a + t i v a ≤ 2
  witness : ∀ i u a, t i u a = 1 → ∃ v, s.edge u v ∧ 0 < t i v a
  cover : ∀ i u v, s.contact i u → s.contact i v →
    Active s (present t) u v → ∀ a, t i u a + t i v a = 2
  pair : ∀ i j x, s.adj i j → s.contact i x → s.contact j x →
    ∀ a b, s.mate i j a ≠ b → t i x a = 2 ∨ t j x b = 2

variable {t : Table I V}

theorem scored_active (h : Scored s t) {u v : V}
    (act : Active s (present (rounded t)) u v) : Active s (present t) u v := by
  refine ⟨act.1, ?_⟩
  rcases act.2 with old | ⟨i, _, hu, hv⟩
  · exact Or.inl old
  obtain ⟨a, b⟩ := uniform_witness (h.link i u v act.1) hu hv 0
  exact Or.inr ⟨i, 0, show 0 < t i u 0 by omega, show 0 < t i v 0 by omega⟩

theorem scored_marks (h : Scored s t) (i : I) (x : V) (a : Copy)
    (m : rounded t i x a = 1) : t i x a = 1 :=
  uniform_marked (h.bound i x) m a

/-- Repeating the rounded scores preserves the rule, including recomputation
of the marked spokes and the dependence of link coverage on copy witnesses. -/
theorem scored_round (h : Scored s t) : Scored s (rounded t) where
  bound := by
    intro i x a
    unfold rounded uniform
    split <;> try split
    all_goals omega
  sub := by
    intro i x _ hx
    have b := h.bound i x
    obtain ⟨a, _, _, ha, _⟩ := positive_major b (uniform_positive b hx)
    exact h.sub i x a ha
  keep := fun i x hx _ => uniform_bare (p := t i x)
    ⟨0, 1, by decide, h.keep i x hx 0, h.keep i x hx 1⟩
  sep := fun i j ne x _ => uniform_separate (s.inj i j ne)
    (h.bound i x) (h.bound j x) (h.sep i j ne x)
  link := fun i u v e _ => uniform_link_le (h.link i u v e)
  witness := by
    intro i u a m
    have ones := uniform_marked (h.bound i u) m
    have pos : 0 < t i u a := by rw [ones]; decide
    obtain ⟨v, e, pv⟩ := h.witness i u a (ones a)
    have active : Active s (present t) u v := ⟨e, Or.inr ⟨i, a, pos, pv⟩⟩
    have eq := h.cover i u v (h.sub i u a pos) (h.sub i v a pv) active
    have v1 : ∀ c, t i v c = 1 := by
      intro c
      have := eq c
      rw [ones c] at this
      omega
    exact ⟨v, e, by simp [rounded, uniform, key, total, v1]⟩
  cover := fun i u v iu iv act _ => uniform_link_eq
    (h.cover i u v iu iv (scored_active h act))
  pair := fun i j x ij ix jx _ _ _ => uniform_compatible (h.pair i j x ij ix jx)

#print axioms scored_active
#print axioms scored_marks
#print axioms scored_round

end Erdos151.RamseyRelative.Owners97
