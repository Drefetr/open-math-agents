import Criterion

/-!
On a disjoint opposite shore put D', D, X' at u, v, w, respectively.
All statements keep the anchors and the induced exterior fixed.
-/

namespace Erdos151.RamseyRelative.Repair
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Components
open Erdos151.RamseyRelative.Direct hiding graph independent_iff Occupation cap_iff Legal triangle_iff

variable {α : Type} {d : Enumeration α} {J : α → α → Prop}
    {P X X' D D' : α → Prop} {C : Nat}

/-- Only the two individual top tests of the other shore are needed.
The retained pairs give disjointness. The missing pairs pay the near tests. -/
structure Shore (d : Enumeration α) (J : α → α → Prop) (P : α → Prop)
    (C : Nat) (X X' D D' : α → Prop) : Prop where
  first : Candidate J d.card (C - 1) P D
  second : Candidate J d.card (C - 1) P D'
  disjoint : Apart D D'
  matchLeft : Apart X D'
  matchRight : Apart X' D
  missLeft : Hits J d.card (C - 2) P (BothRows X D)
  missRight : Hits J d.card (C - 2) P (BothRows X' D')

theorem shore_tests (anc : Anchors d J P C X X') (sh : Shore d J P C X X' D D') :
    Tests d J P C X X' D' D X' := by
  refine ⟨sh.second, sh.first, anc.right, ?_, sh.missLeft, ?_⟩
  · rintro i di (xi | dj | xi)
    · exact sh.matchRight i xi di
    · exact sh.disjoint i di dj
    · exact sh.matchRight i xi di
  · intro I ip ii sz
    obtain ⟨i, hi, cover⟩ := sh.missRight I ip ii sz
    exact ⟨i, hi, cover.symm⟩

theorem disjoint_shore (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (sh : Shore d J P C X X' D D') :
    Works true d J P C (rows X X' D' D X') ∧ ExactRank true 3 ∧
      (sites.sum d).card (region P) = d.card P + 7 :=
  ⟨(inserted_xu_iff ext anc D' D X').mpr ⟨shore_tests anc sh, sh.matchLeft⟩,
    inserted_rank, region_card d P⟩

/-- The very same rows with only xv removed have one additional test. -/
theorem disjoint_shore_deleted_iff (ext : Exterior d J P C) (anc : Anchors d J P C X X')
    (sh : Shore d J P C X X' D D') :
    Works false d J P C (rows X X' D' D X') ↔ Hits J d.card (C - 3) (outside P X X') D' := by
  rw [deleted_xv_iff ext anc]
  constructor
  · rintro ⟨_, lower⟩ I sub ii sz
    obtain ⟨i, hi, cover⟩ := lower I sub ii sz
    exact ⟨i, hi, cover.resolve_right (sub i hi).2.2⟩
  · intro hit
    refine ⟨shore_tests anc sh, ?_⟩
    intro I sub ii sz
    obtain ⟨i, hi, di⟩ := hit I sub ii sz
    exact ⟨i, hi, .inl di⟩

end Erdos151.RamseyRelative.Repair
