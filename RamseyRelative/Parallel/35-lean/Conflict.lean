import Last

/-!
A fixed preliminary choice can fail even if every projection is nonempty.
Here both ranks require the endpoints of the only edge.
-/
namespace Erdos151.RamseyRelative.Repair.Conflict
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

inductive Point where
  | a | b | c | d | e
  deriving DecidableEq

open Point

def enum : Enumeration Point where
  labels := [a, b, c, d, e]
  nodup := by decide
  covers := by intro i; cases i <;> decide

abbrev J (i j : Point) : Prop := (i = a ∧ j = b) ∨ (i = b ∧ j = a)
abbrev P (_ : Point) : Prop := True
abbrev E (_ : Point) : Prop := False
abbrev pt (i j : Point) : Prop := j = i
abbrev R := outside P (pt d) (BothRows (pt c) (pt e))
abbrev F := Demands enum J P 5 (pt c) E E R

private theorem ranks {I : Point → Prop} (ii : Independent J I) :
    enum.card I ≤ 4 ∧
    (enum.card I = 4 → I c ∧ I d ∧ I e) ∧
    (enum.card I = 3 → (I c ∨ I d) ∧ (I c ∨ I e)) ∧
    (enum.card I = 2 → I c ∨ I d ∨ I e) ∧
    (enum.card I = 4 ∨ (enum.card I = 3 ∧ ¬ I c) → I a ∨ I b) := by
  have ab : ¬ (I a ∧ I b) := fun h => ii a b h.1 h.2 (by decide)
  by_cases ha : I a <;> by_cases hb : I b <;> by_cases hc : I c <;>
    by_cases hd : I d <;> by_cases he : I e <;>
    simp [enum, Enumeration.card, ha, hb, hc, hd, he] at ab ⊢

private theorem single (i : Point) : Independent J (pt i) := by
  rintro j k rfl rfl
  cases k <;> decide

theorem inputs : Exterior enum J P 5 ∧ Anchors enum J P 5 (pt c) (pt d) ∧
    Preliminary enum J P 5 (pt c) (pt d) E (pt c) (pt e) E := by
  refine ⟨⟨?_, ?_, ?_, fun _ _ ii => (ranks ii).1, by decide⟩,
    ⟨⟨fun _ _ => trivial, single c, ?_⟩, ⟨fun _ _ => trivial, single d, ?_⟩, ?_⟩,
    ⟨fun _ h => h.elim, fun _ _ => trivial, fun _ _ => trivial, fun _ _ => trivial,
      fun _ _ h => h.elim, single c, single e, fun _ _ h => h.elim, fun _ h => h.elim,
      ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i j _ _
    cases i <;> cases j <;> decide
  · intro i _
    cases i <;> decide
  · intro i j k _ _ _
    rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> cases k <;> decide
  · exact fun _ _ ii sz => ⟨c, ((ranks ii).2.1 sz).1, rfl⟩
  · exact fun _ _ ii sz => ⟨d, ((ranks ii).2.1 sz).2.1, rfl⟩
  · intro I _ ii sz
    exact ((ranks ii).2.2.1 sz).1.elim (fun h => ⟨c,h,.inl rfl⟩) (fun h => ⟨d,h,.inr rfl⟩)
  · exact fun _ _ ii sz _ => ⟨c, ((ranks ii).2.1 sz).1, rfl⟩
  · exact fun _ _ ii sz _ => ⟨e, ((ranks ii).2.1 sz).2.2, rfl⟩
  · exact fun _ _ ii sz => ⟨c, ((ranks ii).2.1 sz).1, .inl rfl⟩
  · intro I _ ii sz _
    exact ((ranks ii).2.2.1 sz).2.elim (fun h => ⟨c,h,.inl rfl⟩) (fun h => ⟨e,h,.inr rfl⟩)
  · intro I sub ii sz
    rcases (ranks ii).2.2.2.1 sz with hc | hd | he
    · exact ⟨c,hc,.inl rfl⟩
    · exact False.elim ((sub d hd).2.2 rfl)
    · exact ⟨e,he,.inr rfl⟩

theorem nonempty (D : Point → Prop) (h : F D) : ∃ i, D i := by
  obtain ⟨I, ⟨_, ii, req⟩, rfl⟩ := h
  have hit : I a ∨ I b := by
    apply (ranks ii).2.2.2.2
    rcases req with ⟨sz, _⟩ | ⟨sz, miss⟩
    · exact .inl sz
    · exact .inr ⟨sz, fun hc => miss c hc (.inl rfl)⟩
  rcases hit with ha | hb
  · exact ⟨a, ha, trivial, by decide, by decide⟩
  · exact ⟨b, hb, trivial, by decide, by decide⟩

theorem singletons : F (pt a) ∧ F (pt b) ∧ J a b := by
  refine ⟨⟨fun i => i ≠ b, ⟨fun _ _ => trivial, ?_, .inl ⟨?_, .inl (fun _ _ h => h)⟩⟩, ?_⟩,
    ⟨fun i => i ≠ a, ⟨fun _ _ => trivial, ?_, .inl ⟨?_, .inl (fun _ _ h => h)⟩⟩, ?_⟩,
    by decide⟩
  · rintro i j hi hj (⟨_, h⟩ | ⟨h, _⟩)
    · exact hj h
    · exact hi h
  · simp [enum, Enumeration.card]
  · funext i
    apply propext
    cases i <;> simp [R, pt, outside, P, BothRows]
  · rintro i j hi hj (⟨h, _⟩ | ⟨_, h⟩)
    · exact hi h
    · exact hj h
  · simp [enum, Enumeration.card]
  · funext i
    apply propext
    cases i <;> simp [R, pt, outside, P, BothRows]

end Erdos151.RamseyRelative.Repair.Conflict
