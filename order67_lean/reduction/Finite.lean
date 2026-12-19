import order67_lean.reduction.Degrees

/-! Finite minimisation on spanning graphs. Ordered pairs count each edge twice,
which keeps the strict inequalities without an unordered-pair quotient. -/

namespace Erdos151.Order67.Reduction

variable {n : Nat} {G H : Graph (Fin n)}

noncomputable def pairs (P : Fin n → Fin n → Prop) : Nat :=
  ((List.finRange n).map fun v => count (P v)).sum

theorem pairs_lt {P R : Fin n → Fin n → Prop} (le : ∀ i j, P i j → R i j)
    {x y : Fin n} (yes : R x y) (no : ¬ P x y) : pairs P < pairs R := by
  have row (i : Fin n) := count_mono (le i)
  have strict := count_lt (le x) yes no
  have sums (l : List (Fin n)) :
      (l.map fun i => count (P i)).sum ≤ (l.map fun i => count (R i)).sum ∧
      (x ∈ l → (l.map fun i => count (P i)).sum < (l.map fun i => count (R i)).sum) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons,List.sum_cons]
      refine ⟨Nat.add_le_add (row i) ih.1,?_⟩
      intro h
      rcases List.mem_cons.mp h with e|h
      · subst i
        exact Nat.add_lt_add_of_lt_of_le strict ih.1
      · exact Nat.add_lt_add_of_le_of_lt (row i) (ih.2 h)
  exact (sums _).2 (List.mem_finRange x)

theorem minimise {α : Type} (f : α → Nat) (P : α → Prop) (a : α) (ha : P a) :
    ∃ b, P b ∧ ∀ c, P c → ¬ f c < f b := by
  suffices ∀ k, ∀ b, P b → f b = k → ∃ d, P d ∧ ∀ c, P c → ¬ f c < f d from
    this _ a ha rfl
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro b hb e
    by_cases better : ∃ c, P c ∧ f c < f b
    · obtain ⟨c,hc,lt⟩ := better
      exact ih (f c) (e ▸ lt) c hc rfl
    · exact ⟨b,hb,fun c hc lt => better ⟨c,hc,lt⟩⟩

theorem Sub.proper_iff (le : Sub H G) :
    ¬ Sub G H ↔ pairs H.adj < pairs G.adj := by
  constructor
  · intro proper
    unfold Sub at proper
    obtain ⟨x,hx⟩ := Classical.not_forall.mp proper
    obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
    obtain ⟨e,miss⟩ := Classical.not_imp.mp hy
    exact pairs_lt (fun _ _ t => le t) e miss
  · intro lt rev
    rw [Graph.ext le rev] at lt
    exact Nat.lt_irrefl _ lt

theorem minimal_iff : Minimal G ↔ ¬ Colourable G ∧
    ∀ J, Sub J G → pairs J.adj < pairs G.adj → Colourable J :=
  ⟨fun m => ⟨m.1,fun J s lt => m.2 J s (s.proper_iff.mpr lt)⟩,
   fun m => ⟨m.1,fun J s p => m.2 J s (s.proper_iff.mp p)⟩⟩

theorem exists_minimal (no : ¬ Colourable G) : ∃ Q, Sub Q G ∧ Minimal Q := by
  obtain ⟨Q,⟨le,bad⟩,least⟩ := minimise (fun J => pairs J.adj)
    (fun J => Sub J G ∧ ¬ Colourable J) G ⟨fun _ _ e => e,no⟩
  refine ⟨Q,le,bad,?_⟩
  intro J sub proper
  apply Classical.byContradiction
  intro badJ
  exact least J ⟨sub.trans le,badJ⟩ (sub.proper_iff.mp proper)

theorem noncolourable_iff_witness :
    ¬ Colourable (marked G) ↔ ∃ Q, Witness G Q := by
  constructor
  · intro h
    obtain ⟨Q,le,m⟩ := exists_minimal h
    exact ⟨Q,le,m⟩
  · rintro ⟨Q,le,m⟩ good
    exact m.1 (good.mono le)

end Erdos151.Order67.Reduction
