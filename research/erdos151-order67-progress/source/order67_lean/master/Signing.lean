import order67_lean.master.Payment

/-! On a reduced graph a nonempty marked link admits no proper two-colouring.
Signing the spokes of such a colouring would contradict termination. Thus
both corrections to the unweighted comparison width vanish. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices
open scoped Classical
variable {G : Host} {x : V}

/-- A proper two-colouring on a nonempty marked link signs just the
incident marked edges. Every touched triangle gets both signs. -/
theorem sign_link (h : NoSigning G) (nonempty : ∃ i, (marked G).adj x i)
    (colour : V → Bool)
    (proper : ∀ i j, (marked G).adj x i → (marked G).adj x j →
      G.adj i j → colour i ≠ colour j) : False := by
  let M := marked G
  let s : Sign V := fun i j =>
    if M.adj i j then
      if i = x then some (colour j) else if j = x then some (colour i) else none
    else none
  have sym : SymmetricSign s := by
    intro i j
    have eq : M.adj i j ↔ M.adj j i := ⟨fun e => M.symm e,fun e => M.symm e⟩
    simp only [s,eq]
    by_cases a : i = x <;> by_cases b : j = x <;> simp [a,b]
  have inc (i : V) (e : M.adj x i) : s x i = some (colour i) := by simp [s,e]
  have touch (i j : V) (t : Tri M x i j) (b : Bool) : Has s b x i j := by
    have a := M.symm t.2.2
    have d := proper i j t.1 a t.2.1.1
    have either : colour i = b ∨ colour j = b := by
      cases u : colour i <;> cases v : colour j <;> cases b <;> simp [u,v] at d ⊢
    rcases either with left|right
    · exact .inl ((inc i t.1).trans (congrArg some left))
    · exact .inr (.inr ((sym j x).trans ((inc j a).trans (congrArg some right))))
  obtain ⟨y,hy⟩ := nonempty
  apply h s
  refine ⟨sym,?_,?_,x,y,colour y,inc y hy⟩
  · intro i j b e
    by_cases a : M.adj i j
    · exact a
    simp [s,a] at e
  intro i j k t
  by_cases a : i = x
  · subst i
    exact iff_of_true (touch j k t false) (touch j k t true)
  by_cases b : j = x
  · subst j
    have rot (d : Bool) : Has s d i x k := by
      rcases touch k i t.rotate d with e|e|e
      · exact .inr (.inl e)
      · exact .inr (.inr e)
      · exact .inl e
    exact iff_of_true (rot false) (rot true)
  by_cases c : k = x
  · subst k
    have rot (d : Bool) : Has s d i j x := by
      rcases touch i j t.rotate.rotate d with e|e|e
      · exact .inr (.inr e)
      · exact .inl e
      · exact .inr (.inl e)
    exact iff_of_true (rot false) (rot true)
  simp [Has,s,a,b,c]

/-- The complement of the retained independent set cannot have
cardinality one. It would form the other class of a bipartite link. -/
theorem no_star (stop : NoSigning G) {r : Nat} (ret : Retains G x r) :
    r + 1 ≠ degree (marked G) x := by
  intro eq
  obtain ⟨I,sz,sub,ind⟩ := ret
  have edge : ∃ i, (marked G).adj x i := by
    apply Classical.byContradiction
    intro none
    have z : degree (marked G) x = 0 := count_empty fun i e => none ⟨i,e⟩
    omega
  apply sign_link stop edge (fun i => decide (I i))
  intro i j xi xj ij
  by_cases hi : I i
  · have hj : ¬ I j := fun t => ind hi t ij
    simp [hi,hj]
  have hj : I j := by
    apply Classical.byContradiction
    intro off
    let J := fun a => I a ∨ a = i
    have first : count I < count J := count_lt (fun _ e => .inl e) (.inr rfl : J i) hi
    have second : count J < degree (marked G) x := by
      apply count_lt (fun a u => u.elim (sub a) (fun e => e.symm ▸ xi)) xj
      exact fun u => u.elim off (fun e => G.loopless i (e ▸ ij))
    omega
  simp [hi,hj]

theorem no_leaf (stop : NoSigning G) (x : V) : degree (marked G) x ≠ 2 := by
  intro eq
  have edge : ∃ i, (marked G).adj x i := by
    apply Classical.byContradiction
    intro none
    have z : degree (marked G) x = 0 := count_empty fun i e => none ⟨i,e⟩
    omega
  obtain ⟨i,e⟩ := edge
  have ret : Retains G x 1 := by
    refine ⟨fun v => v = i,count_singleton i,fun v h => h.symm ▸ e,?_⟩
    rintro _ _ rfl rfl
    exact G.loopless _
  exact no_star stop ret eq.symm

theorem saving_zero (stop : NoSigning G) {r : V → Nat} (ret : ∀ x, Retains G x (r x)) :
    Trim.saving G r = 0 := by
  rw [Trim.saving_eq,← total_zero]
  apply total_congr
  intro x
  simp [no_star stop (ret x),no_leaf stop x]

end Erdos151.Order67.Master
