import Bridge

/-! Equality in the loss bound also controls the top independent sets
of the actual remaining graph, without any further Ramsey input. -/
namespace Erdos151.RamseyRelative.Gap
open Erdos151.RamseyRelative.DegreeThree Erdos151.RamseyRelative.Triple
open Erdos151.RamseyRelative.Direct (Enumeration weight weight_nil weight_cons)

variable {α : Type} {d : Enumeration α} {Q : α → α → Prop}
  {q : Nat} {T I : α → Prop}

private def single : Enumeration Unit := ⟨[()], by decide, by intro a; cases a; decide⟩

/-- In any extremal induced region, every independent row misses some top.
The row only needs to be independent where it meets the region. -/
theorem missed_top (g : Host Q) (tf : TriangleFreeOn Q allV)
    (cap : Capped Q d.card q T) (ext : d.card T = M q)
    (A : α → Prop) (row : Independent Q (fun x => T x ∧ A x)) :
    ∃ S, Inside S T ∧ Independent Q S ∧ d.card S = q ∧ Apart S A := by
  apply Classical.byContradiction
  intro blocked
  let t := select d T
  let K := fun x y : Subtype T => Q x.val y.val
  let L := fun _ _ : Unit => False
  let U := fun (_ : Unit) (x : Subtype T) => A x.val
  have inj : Function.Injective (@Subtype.val α T) := fun _ _ => Subtype.ext
  have adj : ∀ x y, K x y ↔ Q x.val y.val := fun _ _ => Iff.rfl
  have good : Good t q K := induced_good g tf cap t inj (fun x => x.property) adj
  have enlarged : Good (t.sum single) q (graph K L U) := by
    refine ⟨graph_host good.1 ⟨fun _ _ e => e, fun _ e => e⟩, ?_, cap_iff.mpr ?_⟩
    · refine triangle_iff.mpr ⟨good.2.1, fun _ _ _ _ _ _ e => e.elim,
        ?_, fun _ _ e => e.elim⟩
      exact fun _ x y ax ay => row _ _ ⟨x.property, ax⟩ ⟨y.property, ay⟩
    · intro P J _ ind away
      have ub := good.2.2 J (fun _ _ => trivial) ind
      by_cases chosen : P ()
      · have lt : t.card J < q := by
          apply Nat.lt_of_not_ge
          intro lo
          refine blocked ⟨image Subtype.val J, ?_, (independent_image adj J).mpr ind,
            (card_image d t inj J).trans (Nat.le_antisymm ub lo), ?_⟩
          · rintro _ ⟨x, _, rfl⟩
            exact x.property
          · rintro _ ⟨x, jx, rfl⟩
            exact away () chosen x jx
        have eq : single.card P = 1 := by simp [single, Enumeration.card, chosen]
        omega
      · have eq : single.card P = 0 := by simp [single, Enumeration.card, chosen]
        omega
  have over := (maximum q).2 _ ⟨_, _, _, enlarged, rfl⟩
  rw [Enumeration.card_sum] at over
  change (select d T).card allV + single.card allV ≤ M q at over
  have unit : single.card allV = 1 := by simp [single, Enumeration.card, allV]
  rw [select_card, ext, unit] at over
  omega

theorem tight_missed_top (h : Good d q Q) (ext : d.card allV = M q)
    (ind : Independent Q I) (room : d.card I + 3 ≤ q)
    (tight : d.card (closed Q I) ≤ 4 * d.card I) (A : α → Prop)
    (row : Independent Q (fun x => outside Q I x ∧ A x)) :
    ∃ S, Inside S (outside Q I) ∧ Independent Q S ∧
      d.card S = q - d.card I ∧ Apart S A :=
  missed_top h.1 h.2.1 (outside_cap h ind) (closed_tight h ext ind room tight).2 A row

end Erdos151.RamseyRelative.Gap
