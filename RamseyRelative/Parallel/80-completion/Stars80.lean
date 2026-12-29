prelude
import Init.RCases
import Init.Classical
import Init.ByCases

/-!
# Bare edges one above the minimum

Take the bare pairs as the edge type `E`. The two endpoint maps enumerate
each unordered pair once. In the intended application `admissible W` means
that `W` has size C+1 and contains no triangle of the fixed marked graph.

A dispensable edge can be erased while every admissible set still contains
a bare pair. When two erasures always break the cap, the dispensable edges
form an induced star forest. The proof only needs fixed admissibility.
-/

namespace RamseyRelative.Stars80

universe u v

structure System (V : Type u) (E : Type v) where
  left : E → V
  right : E → V
  distinct : ∀ e, left e ≠ right e
  simple : ∀ g e, (left g = left e ∨ left g = right e) →
    (right g = left e ∨ right g = right e) → g = e
  admissible : (V → Prop) → Prop

namespace System

variable {V : Type u} {E : Type v} (s : System V E)

def Incident (e : E) (x : V) : Prop := x = s.left e ∨ x = s.right e

def Contains (W : V → Prop) (e : E) : Prop := W (s.left e) ∧ W (s.right e)

/-- A candidate surviving the listed bare constraints. -/
def Survives (B : E → Prop) (W : V → Prop) : Prop :=
  s.admissible W ∧ ∀ g, s.Contains W g → ¬ B g

/-- This also works after a fixed marked erasure if its new bare pairs
and surviving triangles are incorporated into the admissibility test. -/
theorem nested_filter {L U : E → Prop} (h : ∀ e, L e → U e) (W : V → Prop) :
    s.Survives U W ↔ s.Survives L W ∧
      ∀ g, U g → ¬ L g → ¬ s.Contains W g := by
  constructor
  · rintro ⟨hw, ha⟩
    exact ⟨⟨hw, fun g hg hl => ha g hg (h g hl)⟩,
      fun g hu _ hg => ha g hg hu⟩
  · rintro ⟨⟨hw, ha⟩, hb⟩
    exact ⟨hw, fun g hg hu => hb g hu (ha g hg) hg⟩

/-- Every admissible set contains a bare edge other than e. -/
def Dispensable (e : E) : Prop :=
  ∀ W, s.admissible W → ∃ g, s.Contains W g ∧ g ≠ e

/-- With all of E installed, e is dispensable precisely when the new pairs
hit every witness for its erasure in the older bare graph L. -/
theorem dispensable_iff_hit {L : E → Prop} {e : E} (he : L e) :
    s.Dispensable e ↔ ∀ W, s.Survives (fun g => L g ∧ g ≠ e) W →
      ∃ g, s.Contains W g ∧ ¬ L g := by
  constructor
  · intro hd W hw
    obtain ⟨g, hg, hne⟩ := hd W hw.1
    exact ⟨g, hg, fun hl => hw.2 g hg ⟨hl, hne⟩⟩
  · intro hh W hw
    apply Classical.byContradiction
    intro hn
    obtain ⟨g, hg, hnew⟩ := hh W ⟨hw, fun i hi h => hn ⟨i, hi, h.2⟩⟩
    exact hn ⟨g, hg, fun hge => hnew (hge.symm ▸ he)⟩

/-- After any two distinct bare erasures an admissible set survives. -/
def BreaksPairs : Prop :=
  ∀ e f : E, e ≠ f → ∃ W, s.admissible W ∧ ∀ g, s.Contains W g → g = e ∨ g = f

def Exact (W : V → Prop) (e f : E) : Prop :=
  s.admissible W ∧ ∀ g, s.Contains W g ↔ g = e ∨ g = f

/-- Each unordered pair of dispensable edges occurs as a full bare support. -/
theorem exact_pair (h : s.BreaksPairs) {e f : E}
    (he : s.Dispensable e) (hf : s.Dispensable f) (hne : e ≠ f) :
    ∃ W, s.Exact W e f := by
  obtain ⟨W, hw, hsub⟩ := h e f hne
  obtain ⟨a, ha, haf⟩ := hf W hw
  obtain ⟨b, hb, hbe⟩ := he W hw
  have hae := (hsub a ha).resolve_right haf
  have hbf := (hsub b hb).resolve_left hbe
  refine ⟨W, hw, fun g => ⟨hsub g, ?_⟩⟩
  rintro (rfl | rfl)
  · exact hae ▸ ha
  · exact hbf ▸ hb

/-- A witness cannot pay for two different unordered pairs. -/
theorem unique_pair {e f i j : E} {W : V → Prop}
    (hne : e ≠ f) (ha : s.Exact W e f) (hb : s.Exact W i j) :
    (e = i ∧ f = j) ∨ (e = j ∧ f = i) := by
  have he := (hb.2 e).mp ((ha.2 e).mpr (.inl rfl))
  have hf := (hb.2 f).mp ((ha.2 f).mpr (.inr rfl))
  rcases he with hi | hj
  · exact .inl ⟨hi, hf.resolve_left (fun hfi => hne (hi.trans hfi.symm))⟩
  · exact .inr ⟨hj, hf.resolve_right (fun hfj => hne (hj.trans hfj.symm))⟩

theorem contains_endpoint {W : V → Prop} {e : E} {x : V}
    (he : s.Contains W e) (hx : s.Incident e x) : W x := by
  rcases hx with rfl | rfl
  · exact he.1
  · exact he.2

/-- No third bare edge joins endpoints of two dispensable edges.
In particular a path of three distinct dispensable edges is impossible. -/
theorem no_third_edge (h : s.BreaksPairs) {e f g : E}
    (he : s.Dispensable e) (hf : s.Dispensable f)
    (hl : s.Incident e (s.left g)) (hr : s.Incident f (s.right g)) :
    g = e ∨ g = f := by
  by_cases hef : e = f
  · subst f
    exact .inl (s.simple g e hl hr)
  obtain ⟨W, _, hw⟩ := s.exact_pair h he hf hef
  have ce := (hw e).mpr (.inl rfl)
  have cf := (hw f).mpr (.inr rfl)
  exact (hw g).mp ⟨s.contains_endpoint ce hl, s.contains_endpoint cf hr⟩

def Active (x : V) : Prop := ∃ e, s.Dispensable e ∧ s.Incident e x

def OnlyAt (g : E) (x : V) : Prop :=
  ∀ e, s.Dispensable e → s.Incident e x → e = g

/-- All bare edges on the active vertices are dispensable, and every
dispensable edge has an endpoint on no other dispensable edge. -/
theorem induced_star_forest (h : s.BreaksPairs) :
    (∀ g, s.Active (s.left g) → s.Active (s.right g) → s.Dispensable g) ∧
    (∀ g, s.Dispensable g → s.OnlyAt g (s.left g) ∨ s.OnlyAt g (s.right g)) := by
  constructor
  · rintro g ⟨e, he, hl⟩ ⟨f, hf, hr⟩
    rcases s.no_third_edge h he hf hl hr with rfl | rfl
    · exact he
    · exact hf
  · intro g _
    by_cases hleft : s.OnlyAt g (s.left g)
    · exact .inl hleft
    right
    intro f hf hr
    apply Classical.byContradiction
    intro hfg
    apply hleft
    intro e he hl
    exact ((s.no_third_edge h he hf hl hr).resolve_right (Ne.symm hfg)).symm

#print axioms nested_filter
#print axioms dispensable_iff_hit
#print axioms exact_pair
#print axioms unique_pair
#print axioms no_third_edge
#print axioms induced_star_forest

end System
end RamseyRelative.Stars80
