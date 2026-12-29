import Centre
import Reduction
import Branches
import RowExamples
import Conflict

/-! Graph-level corollaries and controls. -/
namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct

theorem centre_works_iff {α : Type} {d : Enumeration α} {J : α → α → Prop} {C : Nat}
    {P X X' Y₀ V W₀ T : α → Prop} {q : α}
    (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (hq : outside P X X' q) (ny : ¬ Y₀ q) (nw : ¬ W₀ q) :
    Works false d J P C (freeRows X X' (DegreeThree.Insert q Y₀)
      (centreN J P q) V (DegreeThree.Insert q W₀) T) ↔
    CentrePre d J P C X X' q Y₀ W₀ T ∧ CentreLast d J P C X X' q Y₀ V W₀ T :=
  (five_rows_iff ext anc _ _ _ _ _).trans (centre_iff ext anc hq ny nw)

namespace RowExamples
open Point

theorem successes :
    Works false d J P 4 (freeRows AB A D K E K A) ∧
    Works false d J P 4 (freeRows AB B E K A K A) ∧
    Works false d J P 4 (freeRows AB B E K A K E) := by
  have ok := (five_rows_iff exterior overlap.1 _ _ _ _ _).mpr overlap.2
  have eq : (fun i => A i ∧ ¬ A i) = E := by
    funext i
    simp [E]
  have trimmed := trim_t exterior overlap.1 ok
  rw [eq] at trimmed
  exact ⟨(five_rows_iff exterior positive.1 _ _ _ _ _).mpr positive.2, ok, trimmed⟩

/-- An empty top projection on each side of the disjunction and an empty
near projection even though an independent row hits all top demands. -/
theorem empty_demands :
    Demands d J P 4 AB D E (outside P A (BothRows K K)) E ∧
    Demands d J P 4 AB E A (outside P A (BothRows K K)) E ∧
    Demands d J P 4 A D E (outside P B (BothRows K K)) E := by
  have top (Y T : Point → Prop) (miss : Apart P Y ∨ Apart P T) :
      Demands d J P 4 AB Y T (outside P A (BothRows K K)) E :=
    empty_projection_iff.mpr ⟨P, ⟨fun _ h => h, fun _ _ _ _ h => h,
      .inl ⟨by simp [d, Enumeration.card, P], miss⟩⟩, fun _ _ h => h.2.2 (.inl h.2.1)⟩
  refine ⟨top _ _ (.inr fun _ _ h => h), top _ _ (.inl fun _ _ h => h), ?_⟩
  exact empty_projection_iff.mpr ⟨K, ⟨fun _ _ => trivial, fun _ _ _ _ h => h,
    .inr ⟨by simp [d, Enumeration.card, K], fun _ h m => m.elim h id⟩⟩,
    fun _ ki h => h.2.2 (.inl ki)⟩

theorem failures :
    (¬ ∃ V, Works false d J P 4 (freeRows AB A D K V K E)) ∧
    (¬ ∃ V, Works false d J P 4 (freeRows AB A E K V K A)) ∧
    (¬ ∃ V, Works false d J P 4 (freeRows A B D K V K E)) :=
  ⟨empty_projection_blocks exterior positive.1 empty_demands.1,
   empty_projection_blocks exterior positive.1 empty_demands.2.1,
   empty_projection_blocks exterior near_gap.1 empty_demands.2.2⟩

/-- The near {a,b} meets both anchors and misses just Y among X,X',Y.
With K = {c} the yuw mask rules out every possible V. -/
theorem near_trigger :
    (∃ i, AB i ∧ A i) ∧ Apart AB D ∧ d.card AB = 2 ∧
    ¬ ∃ V, Works false d J P 4 (freeRows AB A D D V D A) := by
  have miss : Apart AB D := by
    rintro i hi rfl
    cases hi <;> contradiction
  have sz : d.card AB = 2 := by simp [d, Enumeration.card, AB]
  refine ⟨⟨a, .inl rfl, rfl⟩, miss, sz, ?_⟩
  rintro ⟨V, ok⟩
  have p := ((five_rows_iff exterior positive.1 _ _ _ _ _).mp ok).1
  obtain ⟨i, hi, ki⟩ := p.nearK AB (fun _ _ => trivial) (fun _ _ _ _ h => h)
    sz (.inr (.inr miss))
  exact miss i hi (ki.elim id id)

end RowExamples

namespace Conflict
open Point

theorem certificate : Refutes J R F :=
  conflicting_singletons singletons.2.2 singletons.1 singletons.2.1

/-- At cap five, every projected demand is nonempty but the fixed
preliminary rows cannot be completed. -/
theorem separation :
    Exterior enum J P 5 ∧ Anchors enum J P 5 (pt c) (pt d) ∧
    Preliminary enum J P 5 (pt c) (pt d) E (pt c) (pt e) E ∧
    (∀ D, F D → ∃ i, D i) ∧
    ¬ ∃ V, Works false enum J P 5 (freeRows (pt c) (pt d) E (pt c) V (pt e) E) :=
  ⟨inputs.1, inputs.2.1, inputs.2.2, nonempty,
    (no_last_row_iff inputs.1 inputs.2.1 inputs.2.2).mpr certificate⟩

end Conflict
end Erdos151.RamseyRelative.Repair
