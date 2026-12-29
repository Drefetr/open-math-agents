import Block
import Matching

/-! The six rows for the two-block comparison. Only the first exterior
needs new row formulae. On the second, reuse the four-point construction. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)
open Erdos151.RamseyRelative.Four

variable {p q n m k : Nat}

abbrev FloorV (A : Block p n k) (B : Block q m k) :=
  Sum (Sum A.V B.V) (Fin k)

def redirect (A : Block p n k) (B : Block q m k) (v : B.V) (a : A.V) : Prop :=
  ∃ i, A.x i = a ∧ outer B.K B.U v (B.x i)

def leftRow (A : Block p n k) (B : Block q m k) (W : Witness B) : Port → A.V → Prop
  | .a | .e => A.U false
  | .b | .f => A.U true
  | .c => redirect A B W.w
  | .d => redirect A B W.z

def mergeRow (A : Block p n k) (B : Block q m k) (W : Witness B)
    (s : Port) : FloorV A B → Prop :=
  Sum.elim (Sum.elim (leftRow A B W s) (rows B.K B.U W.z W.w s)) (fun _ => False)

variable (A : Block p n k) (B : Block q m k) (W : Witness B)

private theorem left_ind (s : Port) : Independent A.K (leftRow A B W s) := by
  have base := (triangle_iff.mp A.good.2.1).2.2.1
  have aux (v : B.V) : Independent A.K (redirect A B v) := by
    rintro _ _ ⟨i, rfl, _⟩ ⟨j, rfl, _⟩
    exact A.ind i j
  cases s
  · exact base false
  · exact base true
  · exact aux W.w
  · exact aux W.z
  · exact base false
  · exact base true

private theorem left_sep (s t : Port) (st : link s t) :
    Apart (leftRow A B W s) (leftRow A B W t) := by
  have ab := (triangle_iff.mp A.good.2.1).2.2.2 false true (by decide)
  have offRow (b : Bool) (v : B.V) : Apart (A.U b) (redirect A B v) := by
    rintro _ h ⟨i, rfl, _⟩
    exact A.free i b h
  have disj : Apart (redirect A B W.z) (redirect A B W.w) := by
    rintro _ ⟨i, rfl, hi⟩ ⟨j, eq, hj⟩
    obtain rfl := A.inj eq
    exact W.sep _ hi hj
  have rev {X Y : A.V → Prop} (h : Apart X Y) : Apart Y X := fun x y z => h x z y
  cases s <;> cases t <;> simp only [link, edge, Bool.false_eq_true] at st <;>
    first | contradiction | exact ab | exact rev ab | exact disj | exact rev disj
          | exact offRow false W.w | exact offRow true W.z
          | exact rev (offRow false W.w) | exact rev (offRow true W.z)

/-- An internal matching edge is impossible in every row. For ports c
and d use the clearance of the right anchors, elsewhere the left. -/
private theorem no_mate (s : Port) (i : Fin k) (ha : leftRow A B W s (A.x i))
    (hb : rows B.K B.U W.z W.w s (B.x i)) : False := by
  cases s
  · exact A.free i false ha
  · exact A.free i true ha
  · exact B.free i false hb
  · exact B.free i true hb
  · exact A.free i false ha
  · exact A.free i true ha

theorem merge_rows :
    (∀ s, Independent (field A.K B.K A.x B.x) (mergeRow A B W s)) ∧
      ∀ s t, link s t → Apart (mergeRow A B W s) (mergeRow A B W t) := by
  have right := four_more B.good W.hz W.hw W.sep
  obtain ⟨_, _, ind, sep⟩ := triangle_iff.mp right.2.1
  constructor
  · intro s
    apply (independent_iff _).mpr
    refine ⟨fun _ _ _ _ h => h, (independent_iff _).mpr
      ⟨ind s, left_ind A B W s, ?_⟩, fun _ h => False.elim h⟩
    rintro b hb a ha ⟨i, rfl, rfl⟩
    exact no_mate A B W s i ha hb
  · rintro s t st ((a|b)|i) hs ht
    · exact left_sep A B W s t st a hs ht
    · exact sep s t st b hs ht
    · exact hs

end Erdos151.RamseyRelative.Gap
