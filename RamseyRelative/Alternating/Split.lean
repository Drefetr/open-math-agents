import Two

/-!
Make the missing diagonal a new edge. Only the contacts in the intersection
of its two exterior rows need to be assigned. Either companion gives a
completion of the same core after this assignment.
-/

namespace Erdos151.RamseyRelative.Alternating
open Erdos151.RamseyRelative.DegreeThree

variable {V : Type} {H : V → V → Prop} {m : (V → Prop) → Nat}
  {P A C L R Y Z X : V → Prop} {b : Nat}

/-- L is the retained endpoint row. Y is the unmodified companion row. -/
def TwoRanks (H : V → V → Prop) (m : (V → Prop) → Nat)
    (b : Nat) (P L Y : V → Prop) : Prop :=
  ∀ I, Inside I P → Independent H I →
    (m I = b ∨ (m I + 1 = b ∧ Apart I Y)) → ∃ u, I u ∧ L u

theorem TwoRanks.top (h : TwoRanks H m b P L Y) : Hits H m b P L :=
  fun I ip ind eq => h I ip ind (Or.inl eq)

theorem TwoRanks.mono (h : TwoRanks H m b P L Y) (sub : Inside L R) :
    TwoRanks H m b P R Y := by
  intro I ip ind eligible
  obtain ⟨u, iu, lu⟩ := h I ip ind eligible
  exact ⟨u, iu, sub u lu⟩

/-- Both exclusive parts are kept. Assign X to A and the remaining
    shared contacts to C. -/
abbrev ToLeft (A C X : V → Prop) (u : V) : Prop := A u ∧ (¬ C u ∨ X u)
abbrev ToRight (A C X : V → Prop) (u : V) : Prop := C u ∧ (¬ A u ∨ ¬ X u)

def CanSplit (H : V → V → Prop) (m : (V → Prop) → Nat)
    (b : Nat) (P A C Y Z : V → Prop) : Prop :=
  ∃ X, Inside X (fun u => A u ∧ C u) ∧
    TwoRanks H m b P (ToLeft A C X) Y ∧ TwoRanks H m b P (ToRight A C X) Z

theorem split_iff :
    CanSplit H m b P A C Y Z ↔
    ∃ L R, Inside L A ∧ Inside R C ∧ Apart L R ∧
      TwoRanks H m b P L Y ∧ TwoRanks H m b P R Z := by
  constructor
  · intro h
    obtain ⟨X, _, left, right⟩ := h
    refine ⟨ToLeft A C X, ToRight A C X, fun _ hx => hx.1, fun _ hx => hx.1,
      ?_, left, right⟩
    intro u lu ru
    have xu : X u := Or.elim lu.2 (fun nc => False.elim (nc ru.1)) id
    exact Or.elim ru.2 (fun na => na lu.1) (fun nx => nx xu)
  · intro h
    obtain ⟨L, R, la, rc, dis, left, right⟩ := h
    let X := fun u => L u ∧ C u
    refine ⟨X, fun u hx => ⟨la u hx.1, hx.2⟩, left.mono ?_, right.mono ?_⟩
    · intro u lu
      refine ⟨la u lu, ?_⟩
      by_cases cu : C u
      · exact Or.inr ⟨lu, cu⟩
      · exact Or.inl cu
    · exact fun u ru => ⟨rc u ru, Or.inr (fun xu => dis u xu.1 ru)⟩

/-- Cardinality on the old trace plus two indicators still satisfies
    the fresh insertion rule, including insertion of a new point. -/
theorem counts_weight (count : Counts m) : Counts (weight m) := by
  classical
  intro x U fresh
  cases x with
  | old x =>
    let I : V → Prop := fun u => U (.old u)
    have restore : (fun u => Insert (Added.old x) U (.old u)) = Insert x I := by
      funext u
      simp [Insert, I]
    unfold weight
    rw [restore, count x I fresh]
    simp [Insert, I] <;> omega
  | l => simp [weight, Insert, indicator, fresh] <;> omega
  | r => simp [weight, Insert, indicator, fresh] <;> omega

/-- The new diagonal has endpoints l,r and retained rows L,R.
    The companion sees exactly one endpoint and has exterior row Y.
    Its rank-(b-1) test uses the row of the endpoint it misses. -/
theorem companion_candidate (cy : Candidate H m b P Y) (p q : Prop)
    (one : p ∨ q) (atMostOne : p → q → False)
    (sepL : p → Apart Y L) (sepR : q → Apart Y R)
    (left : q → TwoRanks H m b P L Y) (right : p → TwoRanks H m b P R Y) :
    Candidate (extend H L R True) (weight m) b (ground P) (embedSelection Y p q) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    cases x with
    | old u => exact cy.1 u hx
    | l => exact trivial
    | r => exact trivial
  · intro x y hx hy edge
    cases x with
    | old u =>
      cases y with
      | old v => exact cy.2.1 u v hx hy edge
      | l => exact sepL hy u hx edge
      | r => exact sepR hy u hx edge
    | l =>
      cases y with
      | old v => exact sepL hx v hy edge
      | l => exact edge
      | r => exact atMostOne hx hy
    | r =>
      cases y with
      | old v => exact sepR hx v hy edge
      | l => exact atMostOne hy hx
      | r => exact edge
  · intro U sub free eq
    apply Classical.byContradiction
    intro miss
    let I : V → Prop := fun u => U (.old u)
    have ip : Inside I P := fun u iu => sub (.old u) iu
    have ind : Independent H I := fun u v iu iv => free (.old u) (.old v) iu iv
    have out : Apart I Y := fun u iu yu => miss ⟨.old u, iu, yu⟩
    by_cases l : U .l
    · have np : ¬ p := fun h => miss ⟨.l, l, h⟩
      have r : ¬ U .r := fun h => free .l .r l h trivial
      have size : m I + 1 = b := by simpa [I, weight, indicator, l, r] using eq
      obtain ⟨u, iu, lu⟩ := left (Or.elim one (fun h => False.elim (np h)) id) I ip ind (Or.inr ⟨size, out⟩)
      exact free .l (.old u) l iu lu
    · by_cases r : U .r
      · have nq : ¬ q := fun h => miss ⟨.r, r, h⟩
        have size : m I + 1 = b := by simpa [I, weight, indicator, l, r] using eq
        obtain ⟨u, iu, ru⟩ := right (Or.elim one id (fun h => False.elim (nq h))) I ip ind (Or.inr ⟨size, out⟩)
        exact free .r (.old u) r iu ru
      · have size : m I = b := by simpa [I, weight, indicator, l, r] using eq
        obtain ⟨u, iu, yu⟩ := cy.2.2 I ip ind size
        exact out u iu yu

/-- The core has order |P|+2 and cap b+1 here. The standard
    two-completion repair has order |P|+7 and cap b+2. -/
theorem split_repair (sym : ∀ u v, H u v → H v u) (irr : ∀ u, ¬ H u u)
    (tf : TriangleFreeOn H P) (count : Counts m) (cap : Capped H m (b + 1) P)
    (ap : Inside A P) (cp : Inside C P) (ia : Independent H A) (ic : Independent H C)
    (cy : Candidate H m (b + 1) P Y) (cz : Candidate H m (b + 1) P Z)
    (yc : Apart Y C) (za : Apart Z A) (allocation : CanSplit H m (b + 1) P A C Y Z) :
    ∃ L R, Inside L A ∧ Inside R C ∧ Apart L R ∧ FitsTwo H m (b + 1) P L R True ∧
      ∃ U V' W D E, Repair (extend H L R True) (weight m) (b + 1) (ground P) U V' W D E := by
  obtain ⟨L, R, la, rc, dis, left, right⟩ := split_iff.mp allocation
  have lp : Inside L P := fun u lu => ap u (la u lu)
  have rp : Inside R P := fun u ru => cp u (rc u ru)
  have cl : Candidate H m (b + 1) P L :=
    ⟨lp, fun u v lu lv => ia u v (la u lu) (la v lv), left.top⟩
  have cr : Candidate H m (b + 1) P R :=
    ⟨rp, fun u v ru rv => ic u v (rc u ru) (rc v rv), right.top⟩
  have core := (adjacent_iff lp rp tf cap).mpr ⟨cl, cr, dis⟩
  refine ⟨L, R, la, rc, dis, core, ?_⟩
  have host : Host (extend H L R True) := ⟨extend_symm sym, extend_irr irr⟩
  have side : Side (extend H L R True) (extend H L R True) (ground P) := by
    refine ⟨host.symm, fun _ _ _ _ h => h, fun _ _ _ _ h _ => h, core.1, ?_⟩
    exact fun _ _ _ _ _ _ h _ _ => Or.inl h
  have y : Candidate (extend H L R True) (weight m) (b + 1) (ground P)
      (embedSelection Y False True) :=
    companion_candidate cy False True (Or.inr trivial) (fun h => False.elim h)
      (fun h => False.elim h) (fun _ u yu ru => yc u yu (rc u ru))
      (fun _ => left) (fun h => False.elim h)
  have z : Candidate (extend H L R True) (weight m) (b + 1) (ground P)
      (embedSelection Z True False) :=
    companion_candidate cz True False (Or.inl trivial) (fun _ h => h)
      (fun _ u zu lu => za u zu (la u lu)) (fun h => False.elim h)
      (fun h => False.elim h) (fun _ => right)
  apply two_completions host side (fun _ h => h) (counts_weight count) core.2 _ _ y z
  intro eq
  have bad : embedSelection Y False True .l := by
    rw [eq]
    exact trivial
  exact bad

#print axioms split_iff
#print axioms counts_weight
#print axioms companion_candidate
#print axioms split_repair

end Erdos151.RamseyRelative.Alternating
