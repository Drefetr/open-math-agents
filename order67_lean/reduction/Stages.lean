import order67_lean.reduction.Deletion
import order67_lean.reduction.Completion
import order67_lean.reduction.Finite

/-! The reachable hosts for signing and completion have different orders.
Completion starts only after signing has stopped. -/

namespace Erdos151.Order67.Reduction

variable {V : Type} {G H : Graph V} {n : Nat}

inductive TrimTo (G : Graph V) : Graph V → Prop
  | start : TrimTo G G
  | step {J : Graph V} {s : Sign V} (prev : TrimTo G J)
      (a : Admissible (marked J) s) : TrimTo G a.trim

inductive FillTo (G : Graph V) : Graph V → Prop
  | start : FillTo G G
  | step {J : Graph V} {x y : V} (prev : FillTo G J) (p : Gap J x y) : FillTo G p.fill

theorem Admissible.trim_decreases {G : Graph (Fin n)} {s : Sign (Fin n)}
    (a : Admissible (marked G) s) : pairs a.trim.adj < pairs G.adj := by
  obtain ⟨_,_,e,h⟩ := a.trim_strict
  exact pairs_lt (fun _ _ t => a.trim_sub t) e h

/-- Minimise the number of ordered edges among hosts obtained by actual signings. -/
theorem sign_until_stable (G : Graph (Fin n)) : ∃ J, TrimTo G J ∧ NoSigning J := by
  obtain ⟨J,reach,least⟩ := minimise (fun K => pairs K.adj) (TrimTo G) G .start
  exact ⟨J,reach,fun _ a => least _ (reach.step a) a.trim_decreases⟩

noncomputable def missingPairs (G : Graph (Fin n)) : Nat :=
  pairs (fun x y => x ≠ y ∧ ¬ G.adj x y)

theorem Gap.fill_decreases {G : Graph (Fin n)} {x y : Fin n} (p : Gap G x y) :
    missingPairs p.fill < missingPairs G := by
  apply pairs_lt (x := x) (y := y)
  · exact fun _ _ h => ⟨h.1,fun e => h.2 (p.sub_fill e)⟩
  · exact ⟨p.ne,p.missing⟩
  · exact fun h => h.2 p.fill_bare.1

/-- Minimise the number of ordered nonedges among hosts reached by gap additions. -/
theorem complete_gaps (G : Graph (Fin n)) : ∃ H, FillTo G H ∧ Complete H := by
  obtain ⟨H,reach,least⟩ := minimise missingPairs (FillTo G) G .start
  refine ⟨H,reach,?_⟩
  intro x y ne miss
  apply Classical.byContradiction
  intro apart
  have p : Gap H x y := ⟨ne,miss,apart⟩
  exact least _ (reach.step p) p.fill_decreases

theorem TrimTo.sub (r : TrimTo G H) : Sub H G := by
  induction r with
  | start => exact fun _ _ h => h
  | step _ a ih => exact a.trim_sub.trans ih

theorem TrimTo.bare (r : TrimTo G H) {x y : V} (e : Bare G x y) : Bare H x y := by
  induction r with
  | start => exact e
  | step _ a ih => exact a.trim_bare ih

theorem TrimTo.safe (r : TrimTo G H) {S : V → Prop} : Safe H S → Safe G S := by
  induction r with
  | start => exact id
  | step _ a ih => exact fun h => ih (a.trim_safe h)

theorem TrimTo.witness_iff (r : TrimTo G H) (Q : Graph V) : Witness H Q ↔ Witness G Q := by
  induction r with
  | start => exact Iff.rfl
  | step _ a ih => exact a.trim_witness_iff.trans ih

theorem FillTo.sub (r : FillTo G H) : Sub G H := by
  induction r with
  | start => exact fun _ _ h => h
  | step _ p ih => exact ih.trans p.sub_fill

theorem FillTo.bare (r : FillTo G H) {x y : V} (e : Bare G x y) : Bare H x y := by
  induction r with
  | start => exact e
  | step _ p ih => exact p.keep_bare ih

theorem FillTo.safe (r : FillTo G H) {S : V → Prop} : Safe H S → Safe G S := by
  induction r with
  | start => exact id
  | step _ p ih => exact fun h => ih (p.fill_safe h)

theorem FillTo.tri_iff (r : FillTo G H) (i j k : V) : Tri H i j k ↔ Tri G i j k := by
  induction r with
  | start => exact Iff.rfl
  | step _ p ih => exact p.fill_tri_iff.trans ih

theorem FillTo.marked_eq (r : FillTo G H) : marked H = marked G := by
  induction r with
  | start => rfl
  | step _ p ih => exact p.fill_marked.trans ih

theorem FillTo.witness_iff (r : FillTo G H) (Q : Graph V) : Witness H Q ↔ Witness G Q := by
  unfold Witness
  rw [r.marked_eq]

theorem FillTo.noSigning_iff (r : FillTo G H) : NoSigning H ↔ NoSigning G := by
  unfold NoSigning
  rw [r.marked_eq]

theorem FillTo.k4free (r : FillTo G H) (h : K4Free G) : K4Free H := by
  rw [← k4free_marked_iff,r.marked_eq,k4free_marked_iff]
  exact h

theorem safe_cap_transfer {G H : Graph (Fin n)} (h : Cap G)
    (lift : ∀ S, Safe H S → Safe G S) : Cap H := fun S hs => h S (lift S hs)

theorem noncolourable_transfer {G H : Graph (Fin n)} (bad : ¬ Colourable (marked G))
    (keep : ∀ Q, Witness G Q → Witness H Q) : ¬ Colourable (marked H) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  exact noncolourable_iff_witness.mpr ⟨Q,keep Q w⟩

theorem Admissible.trim_cap {G : Graph (Fin n)} {s : Sign (Fin n)}
    (a : Admissible (marked G) s) (h : Cap G) : Cap a.trim :=
  safe_cap_transfer h (fun _ => a.trim_safe)

theorem Admissible.trim_noncolourable {G : Graph (Fin n)} {s : Sign (Fin n)}
    (a : Admissible (marked G) s) (bad : ¬ Colourable (marked G)) :
    ¬ Colourable (marked a.trim) :=
  noncolourable_transfer bad (fun _ => a.trim_witness_iff.mpr)

theorem Gap.fill_cap {G : Graph (Fin n)} {x y : Fin n} (p : Gap G x y)
    (h : Cap G) : Cap p.fill :=
  safe_cap_transfer h (fun _ => p.fill_safe)

end Erdos151.Order67.Reduction
