import order67_lean.reduction.Stages

/-! The same minimal witnesses survive on the same vertex labels. -/

namespace Erdos151.Order67.Reduction

variable {n : Nat}

/-- No condition on high counts, the Ramsey threshold or any witness catalogue.
The intermediate graph records the boundary between the two operations. -/
theorem reduce (G : Graph (Fin n)) (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) :
    ∃ H, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧
      (∀ ⦃x y⦄, Bare G x y → Bare H x y) ∧
      Sub (marked H) (marked G) ∧ (∀ S, Safe H S → Safe G S) ∧
      (∀ Q, Witness H Q ↔ Witness G Q) ∧
      NoSigning H ∧ Complete H ∧
      ∃ J, TrimTo G J ∧ NoSigning J ∧ FillTo J H := by
  obtain ⟨J,r,stop⟩ := sign_until_stable G
  obtain ⟨H,f,done⟩ := complete_gaps J
  have w (Q) := (f.witness_iff Q).trans (r.witness_iff Q)
  have lift : ∀ S, Safe H S → Safe G S := fun _ h => r.safe (f.safe h)
  have sub : Sub (marked H) (marked G) := by
    rw [f.marked_eq]
    exact r.sub.marked_mono
  exact ⟨H,f.k4free (h4.mono r.sub),safe_cap_transfer cap lift,
    noncolourable_transfer bad (fun Q => (w Q).mpr),fun _ _ e => f.bare (r.bare e),
    sub,lift,w,f.noSigning_iff.mpr stop,done,J,r,stop,f⟩

/-- The order-67 consumer interface. The witness equivalence quantifies over all
spanning subgraphs Q, including graphs with isolated vertices. -/
theorem reduce67 (G : Graph (Fin 67)) (h4 : K4Free G) (cap : Cap G)
    (bad : ¬ Colourable (marked G)) :
    ∃ H, K4Free H ∧ Cap H ∧ ¬ Colourable (marked H) ∧
      (∀ ⦃x y⦄, Bare G x y → Bare H x y) ∧
      (∀ v, bareDegree G v ≤ bareDegree H v) ∧
      (∀ v, 6 ≤ bareDegree G v → 6 ≤ bareDegree H v) ∧
      highCount G ≤ highCount H ∧
      Sub (marked H) (marked G) ∧ (∀ S, Safe H S → Safe G S) ∧
      (∀ Q, Witness H Q ↔ Witness G Q) ∧
      NoSigning H ∧ Complete H ∧ (∀ v, 6 ≤ degree H v ∧ degree H v ≤ 13) ∧
      ∃ J, TrimTo G J ∧ NoSigning J ∧ FillTo J H := by
  obtain ⟨H,h,capH,badH,b,sub,lift,w,stop,done,path⟩ := reduce G h4 cap bad
  exact ⟨H,h,capH,badH,b,bareDegree_mono b,fun _ => high_mono b,highCount_mono b,
    sub,lift,w,stop,done,fun v => ⟨degree_ge h capH done v,degree_le h capH v⟩,path⟩

end Erdos151.Order67.Reduction
