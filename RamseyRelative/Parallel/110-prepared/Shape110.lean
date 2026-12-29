import Basic110

/-! Triangle freedom of the two-copy construction, including the four
cross edges and the matching on old vertices. -/
namespace Prepared110
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Four Erdos151.RamseyRelative.Gap
open Forest86

variable {p q u v : Nat} (A : Frame p u) (B : Frame q v) (le : p ≤ q)

private theorem sites_tf : TriangleFreeOn siteEdge allV := by
  refine triangle_iff.mpr ⟨port_shape.2, port_shape.2, ?_, ?_⟩
  · intro s t w st sw
    cases s <;> cases t <;> simp only [across] at st <;> first
      | contradiction
      | cases w <;> simp [across, link, edge] at sw ⊢
  · intro s t st w sw tw
    cases s <;> cases w <;> simp only [across] at sw <;> first
      | contradiction
      | cases t <;> simp [across, link, edge] at tw st

private theorem left_ind (i : Bool) (s : Port) : Independent A.K (leftAt A B le i s) := by
  have sub (test : Zone → Bool) : Independent A.K (shift A B le test) := by
    rintro _ _ ⟨j, rfl, _⟩ ⟨k, rfl, _⟩
    exact A.ind j k
  cases s
  · exact A.entry i false
  · exact A.entry i true
  · exact sub (S true)
  · exact sub (R true)
  · exact A.entry i false
  · exact A.entry i true

private theorem right_ind (i : Bool) (s : Port) : Independent B.K (rightAt B i s) := by
  cases s
  · exact B.outerR i
  · exact B.outerS i
  · exact B.entry i false
  · exact B.entry i true
  · exact B.entry i false
  · exact B.entry i true

/-- On sites c,d the right endpoint excludes the mate. On the other
sites the left endpoint excludes its partner. -/
private theorem row_ind (i : Bool) (s : Port) :
    Independent (baseEdge A B le) (rowAt A B le i s) := by
  apply (independent_iff _).mpr
  refine ⟨fun _ _ _ _ h => h, (independent_iff _).mpr
    ⟨right_ind B i s, left_ind A B le i s, ?_⟩, fun _ h => False.elim h⟩
  rintro _ hb _ ha ⟨j, rfl, rfl⟩
  cases s
  · exact A.free j i false ha
  · exact A.free j i true ha
  · exact mate_free B le j i false hb
  · exact mate_free B le j i true hb
  · exact A.free j i false ha
  · exact A.free j i true ha

private theorem rev {α : Type} {X Y : α → Prop} (h : Apart X Y) : Apart Y X :=
  fun x y z => h x z y

private theorem off_shift (i b : Bool) (test : Zone → Bool) :
    Apart (endRow A.z i b) (shift A B le test) := by
  rintro _ h ⟨j, rfl, _⟩
  exact A.free j i b h

private theorem left_sep (i : Bool) (s t : Port) (st : link s t) :
    Apart (leftAt A B le i s) (leftAt A B le i t) := by
  have ab : Apart (endRow A.z i false) (endRow A.z i true) := by
    intro a ha hb
    have h := (compatibility (A.z a) i).1
    change L i (A.z a) = true at ha
    change D i (A.z a) = true at hb
    rw [ha, hb] at h
    simp only [Bool.toNat_true] at h
    omega
  have cd : Apart (shift A B le (S true)) (shift A B le (R true)) := by
    rintro _ ⟨j, rfl, hj⟩ ⟨k, eq, hk⟩
    have h := (compatibility (B.z (mate B le j)) true).1
    obtain rfl := A.inj eq
    rw [hj, hk] at h
    simp only [Bool.toNat_true] at h
    omega
  have ac := off_shift A B le i false (S true)
  have bd := off_shift A B le i true (R true)
  cases s <;> cases t <;> simp only [link, edge, Bool.false_eq_true] at st <;>
    first | contradiction | exact ab | exact rev ab | exact cd | exact rev cd
          | exact ac | exact rev ac | exact bd | exact rev bd

private theorem right_sep (i : Bool) (s t : Port) (st : link s t) :
    Apart (rightAt B i s) (rightAt B i t) := by
  intro b hs ht
  have h := (compatibility (B.z b) i).1
  cases s <;> cases t <;> simp only [link, edge, Bool.false_eq_true] at st <;> first
    | contradiction
    | simp only [rightAt, endRow, Bool.false_eq_true, ↓reduceIte] at hs ht
      rw [hs, ht] at h
      simp only [Bool.toNat_true] at h
      omega

private theorem row_sep (i : Bool) (s t : Port) (st : link s t) :
    Apart (rowAt A B le i s) (rowAt A B le i t) := by
  rintro ((a|b)|j)
  · exact left_sep A B le i s t st a
  · exact right_sep B i s t st b
  · exact fun h => False.elim h

/-- Each edge across copies separates an endpoint row from a shift on
the left. On the right use the two cross tests for R₀ and S₀,
then R₁ ⊆ R₀ and S₁ ⊆ S₀ for the other two edges. -/
private theorem cross_sep (s t : Port) (st : across s t) :
    Apart (rowAt A B le true s) (rowAt A B le false t) := by
  have rd (i : Bool) : Apart (rightAt B i .a) (rightAt B (!i) .d) := by
    intro b hr hd
    exact Bool.false_ne_true ((compatibility (B.z b) i).2.1.symm.trans
      (Bool.and_eq_true_iff.mpr ⟨hr, hd⟩))
  have sl (i : Bool) : Apart (rightAt B i .b) (rightAt B (!i) .c) := by
    intro b hs hl
    exact Bool.false_ne_true ((compatibility (B.z b) i).2.2.1.symm.trans
      (Bool.and_eq_true_iff.mpr ⟨hs, hl⟩))
  have rl : Apart (rightAt B true .a) (rightAt B false .c) := by
    intro b hr
    have sub (z : Zone) : R true z = true → R false z = true := by cases z <;> decide
    exact right_sep B false .a .c rfl b (sub (B.z b) hr)
  have sd : Apart (rightAt B true .b) (rightAt B false .d) := by
    intro b hs
    have sub (z : Zone) : S true z = true → S false z = true := by cases z <;> decide
    exact right_sep B false .b .d rfl b (sub (B.z b) hs)
  rintro ((a|b)|j)
  · cases s <;> cases t <;> simp only [across] at st <;> first
      | contradiction
      | exact off_shift A B le true false (S true) a
      | exact off_shift A B le true true (R true) a
      | exact rev (off_shift A B le false true (S true)) a
      | exact rev (off_shift A B le false false (R true)) a
  · cases s <;> cases t <;> simp only [across] at st <;> first
      | contradiction
      | exact rl b
      | exact sd b
      | exact rev (rd false) b
      | exact rev (sl false) b
  · exact fun h => False.elim h

theorem double_shape : Host (joined A B le) ∧ TriangleFreeOn (joined A B le) allV := by
  obtain ⟨host, tf⟩ := field_shape A.host B.host A.tf B.tf A.inj (mate_inj B le)
    A.ind (mate_ind B le)
  refine ⟨graph_host host (graph_host port_shape.1 port_shape.1),
    triangle_iff.mpr ⟨tf, sites_tf, ?_, ?_⟩⟩
  · rintro (s|s)
    · exact row_ind A B le false s
    · exact row_ind A B le true s
  · rintro (s|s) (t|t) st
    · exact row_sep A B le false s t st
    · exact rev (cross_sep A B le t s st)
    · exact cross_sep A B le s t st
    · exact row_sep A B le true s t st

end Prepared110
