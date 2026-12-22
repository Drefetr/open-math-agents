import Order67MaskWitnessPruning
import Order67SequentialCNF

/-! Plain CNF clauses that follow from a finite mask projection realization. -/

namespace Erdos151.Order67

open Std.Sat

universe u v w

variable {Source : Type u} {Row : Type v} {Mask : Type w}
variable [DecidableEq Row] [DecidableEq Mask]

/-- Tag source-indexed rows separately from physical mask indicators. -/
abbrev MaskWitnessVar (Source : Type u) (Row : Type v) (Mask : Type w) :=
  Sum (Source × Row) Mask

/-- A row bit indicates the chosen row of its source. A mask bit indicates
membership in the actual set of masks. -/
def maskWitnessValue (actual : Finset Mask) (chosen : Source → Row) :
    MaskWitnessVar Source Row Mask → Bool
  | .inl (s, r) => decide (chosen s = r)
  | .inr m => decide (m ∈ actual)

/-- Transport the witness assignment to numbered variables. Numbers outside
the relabeling have no effect on the certified literals. -/
noncomputable def maskWitnessAssignment
    (label : MaskWitnessVar Source Row Mask → Nat)
    (actual : Finset Mask) (chosen : Source → Row) (n : Nat) : Bool := by
  classical
  exact if h : ∃ x, label x = n then maskWitnessValue actual chosen (Classical.choose h)
    else false

theorem maskWitnessAssignment_label
    {label : MaskWitnessVar Source Row Mask → Nat} (hLabel : Function.Injective label)
    (actual : Finset Mask) (chosen : Source → Row) (x : MaskWitnessVar Source Row Mask) :
    maskWitnessAssignment label actual chosen (label x) = maskWitnessValue actual chosen x := by
  classical
  have hx : ∃ y, label y = label x := ⟨x, rfl⟩
  unfold maskWitnessAssignment
  rw [dif_pos hx, hLabel (Classical.choose_spec hx)]

private theorem maskWitness_clause_of_literal
    {label : MaskWitnessVar Source Row Mask → Nat} (hLabel : Function.Injective label)
    {actual : Finset Mask} {chosen : Source → Row} {clause : CNF.Clause Nat}
    {x : MaskWitnessVar Source Row Mask} {sign : Bool}
    (hLiteral : (label x, sign) ∈ clause) (hValue : maskWitnessValue actual chosen x = sign) :
    clause.eval (maskWitnessAssignment label actual chosen) = true := by
  have hValue' : literalValue (maskWitnessAssignment label actual chosen) (label x, sign) = true := by
    simp [literalValue, maskWitnessAssignment_label hLabel, hValue]
  simpa [CNF.Clause.eval, List.any_eq_true, literalValue] using
    (show ∃ l ∈ clause, literalValue (maskWitnessAssignment label actual chosen) l = true from
      ⟨(label x, sign), hLiteral, hValue'⟩)

variable [DecidableEq Source]

/-- Five plain clause families. Stating them by literal membership permits any
literal order and harmless extra literals in an archived clause. Pools are
clipped to the mask universe, and guarded pools may also be clipped to masks
allowed by that row. -/
inductive MaskProjection.PlainClause (P : MaskProjection Source Row Mask)
    (compatible : Source → Row → Source → Row → Prop)
    (label : MaskWitnessVar Source Row Mask → Nat) (clause : CNF.Clause Nat) : Prop
  | someRow (s : Source) (hs : s ∈ P.sources)
      (positive : ∀ r ∈ P.liveRows s, (label (.inl (s, r)), true) ∈ clause)
  | disallowedMask (s : Source) (hs : s ∈ P.sources) (r : Row) (m : Mask)
      (disallowed : m ∉ P.allows r)
      (negativeRow : (label (.inl (s, r)), false) ∈ clause)
      (negativeMask : (label (.inr m), false) ∈ clause)
  | globalPool (Q : Finset Mask) (hQ : Q ∈ P.globalRequests)
      (positive : ∀ m ∈ P.maskUniverse, m ∈ Q → (label (.inr m), true) ∈ clause)
  | localPool (s : Source) (hs : s ∈ P.sources) (r : Row)
      (Q : Finset Mask) (hQ : Q ∈ P.localRequests r)
      (negativeRow : (label (.inl (s, r)), false) ∈ clause)
      (positive : ∀ m ∈ P.maskUniverse, m ∈ Q → m ∈ P.allows r →
        (label (.inr m), true) ∈ clause)
  | incompatibleRows (s t : Source) (hs : s ∈ P.sources) (ht : t ∈ P.sources)
      (distinct : s ≠ t) (r q : Row) (incompatible : ¬ compatible s r t q)
      (negativeFirst : (label (.inl (s, r)), false) ∈ clause)
      (negativeSecond : (label (.inl (t, q)), false) ∈ clause)

/-- The assignment from a realization satisfies any certified plain clause. -/
theorem MaskProjection.PlainClause.satisfied
    {P : MaskProjection Source Row Mask} {actual : Finset Mask} {chosen : Source → Row}
    {compatible : Source → Row → Source → Row → Prop}
    {label : MaskWitnessVar Source Row Mask → Nat} (hLabel : Function.Injective label)
    (hReal : MaskRealizes P actual chosen)
    (hCompatible : ∀ s ∈ P.sources, ∀ t ∈ P.sources, s ≠ t → compatible s (chosen s) t (chosen t))
    {clause : CNF.Clause Nat} (hClause : P.PlainClause compatible label clause) :
    clause.eval (maskWitnessAssignment label actual chosen) = true := by
  rcases hReal with ⟨hUniverse, hLive, hAllows, hGlobal, hLocal⟩
  cases hClause with
  | someRow s hs positive =>
    exact maskWitness_clause_of_literal hLabel (positive (chosen s) (hLive s hs))
      (by simp [maskWitnessValue])
  | disallowedMask s hs r m disallowed negativeRow negativeMask =>
    by_cases hr : chosen s = r
    · apply maskWitness_clause_of_literal hLabel negativeMask
      have hm : m ∉ actual := by
        intro h
        apply disallowed
        simpa [hr] using hAllows s hs h
      simp [maskWitnessValue, hm]
    · exact maskWitness_clause_of_literal hLabel negativeRow (by simp [maskWitnessValue, hr])
  | globalPool Q hQ positive =>
    obtain ⟨m, hm, hmQ⟩ := hGlobal Q hQ
    exact maskWitness_clause_of_literal hLabel (positive m (hUniverse hm) hmQ)
      (by simp [maskWitnessValue, hm])
  | localPool s hs r Q hQ negativeRow positive =>
    by_cases hr : chosen s = r
    · subst r
      obtain ⟨m, hm, hmQ⟩ := hLocal s hs Q hQ
      exact maskWitness_clause_of_literal hLabel (positive m (hUniverse hm) hmQ (hAllows s hs hm))
        (by simp [maskWitnessValue, hm])
    · exact maskWitness_clause_of_literal hLabel negativeRow (by simp [maskWitnessValue, hr])
  | incompatibleRows s t hs ht distinct r q incompatible negativeFirst negativeSecond =>
    by_cases hr : chosen s = r
    · have hq : chosen t ≠ q := by
        intro he
        apply incompatible
        simpa [hr, he] using hCompatible s hs t ht distinct
      exact maskWitness_clause_of_literal hLabel negativeSecond (by simp [maskWitnessValue, hq])
    · exact maskWitness_clause_of_literal hLabel negativeFirst (by simp [maskWitnessValue, hr])

/-- One witness assignment satisfies an arbitrary collection of certified
plain clauses, including a reduced clause set of a full encoding. -/
theorem MaskProjection.plainCNF_sat
    {P : MaskProjection Source Row Mask} {actual : Finset Mask} {chosen : Source → Row}
    {compatible : Source → Row → Source → Row → Prop}
    {label : MaskWitnessVar Source Row Mask → Nat} (hLabel : Function.Injective label)
    (hReal : MaskRealizes P actual chosen)
    (hCompatible : ∀ s ∈ P.sources, ∀ t ∈ P.sources, s ≠ t → compatible s (chosen s) t (chosen t))
    {formula : CNF Nat} (hClauses : ∀ c ∈ formula.clauses, P.PlainClause compatible label c) :
    formula.Sat (maskWitnessAssignment label actual chosen) := by
  unfold CNF.Sat CNF.eval
  rw [Array.all_eq_true_iff_forall_mem]
  exact fun c hc => (hClauses c hc).satisfied hLabel hReal hCompatible

end Erdos151.Order67
