import FreeRows

/-!
Small exact controls on one abstract exterior. All three trace ranks are
present. K is used at both u and w. No ambient realization is assumed.
-/

namespace Erdos151.RamseyRelative.Repair.RowExamples
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

inductive Point where
  | a | b | c
  deriving DecidableEq

open Point

def d : Enumeration Point where
  labels := [a,b,c]
  nodup := by decide
  covers := by intro i; cases i <;> decide

abbrev J (_ _ : Point) : Prop := False
abbrev P (_ : Point) : Prop := True
abbrev E (_ : Point) : Prop := False
abbrev A (i : Point) : Prop := i = a
abbrev B (i : Point) : Prop := i = b
abbrev D (i : Point) : Prop := i = c
abbrev AB (i : Point) : Prop := i = a ∨ i = b
abbrev K (i : Point) : Prop := i ≠ a

private theorem ind (I : Point → Prop) : Independent J I := fun _ _ _ _ h => h

theorem exterior : Exterior d J P 4 := by
  refine ⟨fun _ _ _ _ h => h, fun _ _ h => h, fun _ _ _ _ _ _ h => h.elim, ?_, by decide⟩
  intro I sub _
  exact Nat.le_trans (d.mono I P sub) (by simp [d, Enumeration.card, P])

private theorem ranks (I : Point → Prop) :
    (d.card I = 3 → ∀ i, I i) ∧
    (d.card I = 2 → (I a ∨ I b) ∧ (I b ∨ I c)) ∧
    (d.card I = 1 → ∃ i, I i) := by
  have all : (∀ i, I i) ↔ I a ∧ I b ∧ I c :=
    ⟨fun h => ⟨h a, h b, h c⟩, by rintro ⟨ha, hb, hc⟩ i; cases i <;> assumption⟩
  have somePt : (∃ i, I i) ↔ I a ∨ I b ∨ I c := by
    constructor
    · rintro ⟨i, hi⟩
      cases i <;> simp [hi]
    · rintro (ha | hb | hc)
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
      · exact ⟨c, hc⟩
  rw [all, somePt]
  by_cases ha : I a <;> by_cases hb : I b <;> by_cases hc : I c <;>
    simp [d, Enumeration.card, ha, hb, hc]

theorem anchors {X X' : Point → Prop} (xa : X a) (z : X' a ∨ X' b)
    (xb : X b ∨ X' b) : Anchors d J P 4 X X' := by
  refine ⟨⟨fun _ _ => trivial, ind _, fun I _ _ sz => ⟨a, (ranks I).1 sz a, xa⟩⟩,
    ⟨fun _ _ => trivial, ind _, ?_⟩, ?_⟩
  · intro I _ _ sz
    exact z.elim (fun h => ⟨a, (ranks I).1 sz a, h⟩) (fun h => ⟨b, (ranks I).1 sz b, h⟩)
  · intro I _ _ sz
    exact ((ranks I).2.1 sz).1.elim (fun ha => ⟨a, ha, .inl xa⟩) (fun hb => ⟨b, hb, xb⟩)

theorem preliminary {X X' Y T : Point → Prop} (xa : X a) (xc : ¬ X c) (zc : ¬ X' c)
    (ys : Inside Y D) (ts : Inside T A) : Preliminary d J P 4 X X' Y K K T := by
  have top (I : Point → Prop) (sz : d.card I = 3) : ∃ i, I i ∧ K i :=
    ⟨b, (ranks I).1 sz b, by decide⟩
  refine ⟨?_, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
    ind _, ind _, ind _, ind _, ?_, fun I _ _ sz _ => top I sz,
    fun I _ _ sz _ => top I sz, ?_, ?_, ?_⟩
  · intro i hi
    have eq : i = c := ys i hi
    subst i
    exact ⟨trivial, xc, zc⟩
  · intro i ti h
    have eq : i = a := ts i ti
    subst i
    exact h.elim (fun hk => (hk.elim id id) rfl) (fun hy => by cases ys a hy)
  · intro I _ _ sz
    obtain ⟨i, hi, ki⟩ := top I sz
    exact ⟨i, hi, .inl ki⟩
  · intro I _ _ sz _
    rcases ((ranks I).2.1 sz).2 with hb | hc
    · exact ⟨b, hb, .inl (by decide)⟩
    · exact ⟨c, hc, .inl (by decide)⟩
  · intro I sub _ sz
    obtain ⟨i, hi⟩ := (ranks I).2.2 sz
    exact ⟨i, hi, .inl (by intro eq; subst i; exact (sub a hi).2.1 xa)⟩

private theorem ab_covers {V T : Point → Prop} :
    FilterHits d J (4 - 2) P (fun I => Apart I (BothRows AB T)) V := by
  intro I _ _ sz miss
  rcases ((ranks I).2.1 sz).1 with ha | hb
  · exact False.elim (miss a ha (.inl (.inl rfl)))
  · exact False.elim (miss b hb (.inl (.inr rfl)))

/-- Both optional rows meet the unique top, so an empty last row suffices. -/
theorem positive : Anchors d J P 4 AB A ∧ Preliminary d J P 4 AB A D K K A ∧
    LastRow d J P 4 AB A D K E K A := by
  refine ⟨anchors (by decide) (by decide) (by decide),
    preliminary (by decide) (by decide) (by decide) (fun _ h => h) (fun _ h => h),
    fun _ h => h.elim, ind _, ?_, ab_covers⟩
  rintro I _ _ sz (hy | ht)
  · exact False.elim (hy c ((ranks I).1 sz c) rfl)
  · exact False.elim (ht a ((ranks I).1 sz a) rfl)

/-- With the same anchors, missing either Y or T creates the demand
P ∩ (P ∖ (A ∪ K)) = ∅. All preliminary tests still pass. -/
theorem top_gap {Y T : Point → Prop} (ys : Inside Y D) (ts : Inside T A)
    (missing : Apart P Y ∨ Apart P T) :
    Preliminary d J P 4 AB A Y K K T ∧ ¬ ∃ V, LastRow d J P 4 AB A Y K V K T := by
  refine ⟨preliminary (by decide) (by decide) (by decide) ys ts, ?_⟩
  rintro ⟨V, last⟩
  obtain ⟨i, _, vi⟩ := last.topV P (fun _ h => h) (ind _) (by simp [d, Enumeration.card, P]) missing
  have off := last.subV i vi
  exact off.2.2 (.inl off.2.1)

/-- Apply the two disjuncts separately. Neither empty row works here. -/
theorem or_gaps :
    (Preliminary d J P 4 AB A D K K E ∧ ¬ ∃ V, LastRow d J P 4 AB A D K V K E) ∧
    (Preliminary d J P 4 AB A E K K A ∧ ¬ ∃ V, LastRow d J P 4 AB A E K V K A) :=
  ⟨top_gap (fun _ h => h) (fun _ h => h.elim) (.inr (fun _ _ h => h)),
   top_gap (fun _ h => h.elim) (fun _ h => h) (.inl (fun _ _ h => h))⟩

/-- Here the top misses Y, so V really is needed. We take V = T ⊆ X
and U = W as before. -/
theorem overlap : Anchors d J P 4 AB B ∧ Preliminary d J P 4 AB B E K K A ∧
    LastRow d J P 4 AB B E K A K A := by
  refine ⟨anchors (by decide) (by decide) (by decide),
    preliminary (by decide) (by decide) (by decide) (fun _ h => h.elim) (fun _ h => h),
    ?_, ind _, fun I _ _ sz _ => ⟨a, (ranks I).1 sz a, rfl⟩, ab_covers⟩
  rintro i rfl
  exact ⟨trivial, by decide, by decide⟩

/-- R = {a} meets the unique top. The near {b,c} misses X ∪ T and
projects to the empty set, so even this nonempty domain fails. -/
theorem near_gap : Anchors d J P 4 A B ∧ Preliminary d J P 4 A B D K K E ∧
    Inside A (outside P B (BothRows K K)) ∧ Hits J d.card 3 P A ∧
    ¬ ∃ V, LastRow d J P 4 A B D K V K E := by
  refine ⟨anchors (by decide) (by decide) (by decide),
    preliminary (by decide) (by decide) (by decide) (fun _ h => h) (fun _ h => h.elim),
    ?_, fun I _ _ sz => ⟨a, (ranks I).1 sz a, rfl⟩, ?_⟩
  · rintro i rfl
    exact ⟨trivial, by decide, by decide⟩
  · rintro ⟨V, last⟩
    obtain ⟨i, ki, vi⟩ := last.nearV K (fun _ _ => trivial) (ind _)
      (by simp [d, Enumeration.card, K]) (fun _ h bad => bad.elim h id)
    exact (last.subV i vi).2.2 (.inl ki)

end Erdos151.RamseyRelative.Repair.RowExamples
