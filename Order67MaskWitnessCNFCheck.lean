import Order67MaskWitnessCNF

/-! Executable validation of the provenance tags in a plain mask-witness CNF. -/

namespace Erdos151.Order67

open Std.Sat

universe u v w

/-- Proposed provenance for one numbered clause. The checker validates the
source, row, mask and pool data against the given projection. -/
inductive MaskWitnessClauseTag (Source : Type u) (Row : Type v) (Mask : Type w) where
  | someRow (s : Source)
  | disallowedMask (s : Source) (r : Row) (m : Mask)
  | globalPool (pool : Finset Mask)
  | localPool (s : Source) (r : Row) (pool : Finset Mask)
  | incompatibleRows (s : Source) (r : Row) (t : Source) (q : Row)

variable {Source : Type u} {Row : Type v} {Mask : Type w}
variable [DecidableEq Source] [DecidableEq Row] [DecidableEq Mask]

/-- Check the required signed literals and the finite facts for the proposed
clause. Extra literals and the order of literals are immaterial. -/
def checkMaskWitnessClause (P : MaskProjection Source Row Mask)
    (compatible : Source → Row → Source → Row → Bool)
    (label : MaskWitnessVar Source Row Mask → Nat) (clause : CNF.Clause Nat) :
    MaskWitnessClauseTag Source Row Mask → Bool
  | .someRow s => decide (s ∈ P.sources ∧
      ∀ r ∈ P.liveRows s, (label (.inl (s, r)), true) ∈ clause)
  | .disallowedMask s r m => decide (s ∈ P.sources ∧ r ∈ P.liveRows s ∧
      m ∈ P.maskUniverse ∧ m ∉ P.allows r ∧
      (label (.inl (s, r)), false) ∈ clause ∧ (label (.inr m), false) ∈ clause)
  | .globalPool Q => decide (Q ∈ P.globalRequests ∧
      ∀ m ∈ P.maskUniverse, m ∈ Q → (label (.inr m), true) ∈ clause)
  | .localPool s r Q => decide (s ∈ P.sources ∧ r ∈ P.liveRows s ∧
      Q ∈ P.localRequests r ∧ (label (.inl (s, r)), false) ∈ clause ∧
      ∀ m ∈ P.maskUniverse, m ∈ Q → m ∈ P.allows r → (label (.inr m), true) ∈ clause)
  | .incompatibleRows s r t q => decide (s ∈ P.sources ∧ t ∈ P.sources ∧
      r ∈ P.liveRows s ∧ q ∈ P.liveRows t ∧ s ≠ t ∧ compatible s r t q = false ∧
      (label (.inl (s, r)), false) ∈ clause ∧ (label (.inl (t, q)), false) ∈ clause)

theorem checkMaskWitnessClause_sound {P : MaskProjection Source Row Mask}
    {compatible : Source → Row → Source → Row → Bool}
    {label : MaskWitnessVar Source Row Mask → Nat} {clause : CNF.Clause Nat}
    {tag : MaskWitnessClauseTag Source Row Mask}
    (h : checkMaskWitnessClause P compatible label clause tag = true) :
    P.PlainClause (fun s r t q => compatible s r t q = true) label clause := by
  cases tag <;> simp only [checkMaskWitnessClause] at h
  case someRow s =>
    obtain ⟨hs, hRows⟩ := of_decide_eq_true h
    exact .someRow s hs hRows
  case disallowedMask s r m =>
    obtain ⟨hs, _, _, hm, hrLit, hmLit⟩ := of_decide_eq_true h
    exact .disallowedMask s hs r m hm hrLit hmLit
  case globalPool Q =>
    obtain ⟨hQ, hLits⟩ := of_decide_eq_true h
    exact .globalPool Q hQ hLits
  case localPool s r Q =>
    obtain ⟨hs, _, hQ, hrLit, hmLits⟩ := of_decide_eq_true h
    exact .localPool s hs r Q hQ hrLit hmLits
  case incompatibleRows s r t q =>
    obtain ⟨hs, ht, _, _, hne, hIncompatible, hrLit, hqLit⟩ := of_decide_eq_true h
    exact .incompatibleRows s t hs ht hne r q (by simp [hIncompatible]) hrLit hqLit

/-- Require exactly one provenance tag for each numbered clause. -/
def checkMaskWitnessCNF (P : MaskProjection Source Row Mask)
    (compatible : Source → Row → Source → Row → Bool)
    (label : MaskWitnessVar Source Row Mask → Nat) (formula : CNF Nat)
    (tags : Array (MaskWitnessClauseTag Source Row Mask)) : Bool :=
  decide (formula.clauses.size = tags.size) &&
    (formula.clauses.zip tags).all (fun (c, tag) => checkMaskWitnessClause P compatible label c tag)

theorem checkMaskWitnessCNF_sound {P : MaskProjection Source Row Mask}
    {compatible : Source → Row → Source → Row → Bool}
    {label : MaskWitnessVar Source Row Mask → Nat} {formula : CNF Nat}
    {tags : Array (MaskWitnessClauseTag Source Row Mask)}
    (h : checkMaskWitnessCNF P compatible label formula tags = true) :
    ∀ c ∈ formula.clauses, P.PlainClause (fun s r t q => compatible s r t q = true) label c := by
  simp only [checkMaskWitnessCNF, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  obtain ⟨hSize, hAll⟩ := h
  intro c hc
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hc
  have hiTags : i < tags.size := hSize ▸ hi
  have hiZip : i < (formula.clauses.zip tags).size := by simpa [hSize] using hiTags
  have hPair : (formula.clauses[i], tags[i]) ∈ formula.clauses.zip tags :=
    Array.mem_iff_getElem.mpr ⟨i, hiZip, Array.getElem_zip⟩
  exact checkMaskWitnessClause_sound (Array.all_eq_true_iff_forall_mem.mp hAll _ hPair)

/-- An accepted plain formula is satisfied by the assignment of any realization
whose actual rows pass the Boolean compatibility predicate. -/
theorem checkMaskWitnessCNF_sat {P : MaskProjection Source Row Mask}
    {actual : Finset Mask} {chosen : Source → Row}
    {compatible : Source → Row → Source → Row → Bool}
    {label : MaskWitnessVar Source Row Mask → Nat} {formula : CNF Nat}
    {tags : Array (MaskWitnessClauseTag Source Row Mask)}
    (h : checkMaskWitnessCNF P compatible label formula tags = true)
    (hLabel : Function.Injective label) (hReal : MaskRealizes P actual chosen)
    (hCompatible : ∀ s ∈ P.sources, ∀ t ∈ P.sources, s ≠ t →
      compatible s (chosen s) t (chosen t) = true) :
    formula.Sat (maskWitnessAssignment label actual chosen) :=
  MaskProjection.plainCNF_sat hLabel hReal hCompatible (checkMaskWitnessCNF_sound h)

section Smoke

private def smokeProjection : MaskProjection Nat Nat Nat where
  sources := {0, 1}
  maskUniverse := {0, 1}
  liveRows := fun _ => {0, 1}
  allows := fun r => if r = 0 then {0} else {0, 1}
  globalRequests := {{0, 1}}
  localRequests := fun _ => {{0, 1}}

private def smokeLabel : MaskWitnessVar Nat Nat Nat → Nat
  | .inl (s, r) => 1 + 2 * s + r
  | .inr m => 5 + m

private def smokeCompatible : Nat → Nat → Nat → Nat → Bool :=
  fun _ r _ q => decide (r ≠ q)

private def smokeFormula : CNF Nat :=
  ⟨#[[(2, true), (1, true)], [(1, false), (6, false)], [(5, true), (6, true)],
      [(5, true), (1, false)], [(1, false), (3, false)]]⟩

example : checkMaskWitnessCNF smokeProjection smokeCompatible smokeLabel smokeFormula
    #[.someRow 0, .disallowedMask 0 0 1, .globalPool {0, 1}, .localPool 0 0 {0, 1},
      .incompatibleRows 0 0 1 0] = true := by decide +kernel

example : checkMaskWitnessCNF smokeProjection smokeCompatible smokeLabel smokeFormula #[] = false :=
  by decide +kernel

example : checkMaskWitnessClause smokeProjection smokeCompatible smokeLabel [(1, true)]
    (.someRow 0) = false := by decide +kernel

end Smoke

end Erdos151.Order67
