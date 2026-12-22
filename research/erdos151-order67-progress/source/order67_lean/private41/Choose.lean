import order67_lean.exterior41.Exterior41

/-! Independent selections of marked singles. The graph here is the ambient
host. Neither the comparison colouring nor the exterior size enters. -/

namespace Erdos151.Order67.Private41
open Reduction Exterior41

variable {G : Host} {A : Set67}

/-- At sizes three through five an independent pair suffices. -/
theorem chooseSmall (tri : ∀ i j k, A i → A j → A k → ¬ Tri G i j k)
    (small : count A ≤ 5) :
    ∃ B : Set67, (∀ y, B y → A y) ∧ Independent G B ∧
      count A ≤ 2 * count B + (if count A = 5 then 1 else 0) := by
  by_cases edge : ∃ x y, A x ∧ A y ∧ G.adj x y
  · obtain ⟨x,y,hx,hy,xy⟩ := edge
    by_cases two : count A ≤ 2
    · refine ⟨fun i => i = x,fun _ e => e.symm ▸ hx,?_,?_⟩
      · rintro i j rfl rfl
        exact G.loopless _
      · rw [count_singleton]
        omega
    have third : ∃ z, A z ∧ z ≠ x ∧ z ≠ y := by
      apply Classical.byContradiction
      intro no
      have cover := count_cover_le (U := A) (S := fun i => i = x) (T := fun i => i = y)
        (fun z hz => Classical.or_iff_not_imp_left.mpr fun zx =>
          Classical.byContradiction fun zy => no ⟨z,hz,zx,zy⟩)
      rw [count_singleton,count_singleton] at cover
      omega
    obtain ⟨z,hz,zx,zy⟩ := third
    have miss : ∃ u, A u ∧ z ≠ u ∧ ¬ G.adj z u := by
      by_cases e : G.adj z x
      · exact ⟨y,hy,zy,fun f => tri x y z hx hy hz ⟨xy,G.symm f,e⟩⟩
      · exact ⟨x,hx,zx,e⟩
    obtain ⟨u,hu,ne,off⟩ := miss
    let B := fun i => i = z ∨ i = u
    refine ⟨B,fun _ h => h.elim (fun e => e.symm ▸ hz) (fun e => e.symm ▸ hu),?_,?_⟩
    · rintro i j (rfl|rfl) (rfl|rfl)
      · exact G.loopless _
      · exact off
      · exact fun e => off (G.symm e)
      · exact G.loopless _
    · have size := count_disjoint_le (U := B) (S := fun i => i = z) (T := fun i => i = u)
        (fun _ e => .inl e) (fun _ e => .inr e) (fun _ e f => ne (e.symm.trans f))
      rw [count_singleton,count_singleton] at size
      split <;> omega
  · exact ⟨A,fun _ h => h,fun i j hi hj e => edge ⟨i,j,hi,hj,e⟩,by omega⟩

/-- A maximum choice also satisfies the allowance, including the exceptional
unit at five. Maximisation is local to the fixed anchor. -/
theorem chooseMaximum (tri : ∀ i j k, A i → A j → A k → ¬ Tri G i j k)
    (small : count A ≤ 5) :
    ∃ B : Set67, (∀ y, B y → A y) ∧ Independent G B ∧
      count A ≤ 2 * count B + (if count A = 5 then 1 else 0) ∧
      ∀ C : Set67, (∀ y, C y → A y) → Independent G C → count C ≤ count B := by
  obtain ⟨D,sub,ind,bound⟩ := chooseSmall tri small
  obtain ⟨B,⟨inc,free⟩,least⟩ := minimise (fun S : Set67 => count A - count S)
    (fun S => (∀ y, S y → A y) ∧ Independent G S) D ⟨sub,ind⟩
  have best (C : Set67) (le : ∀ y, C y → A y) (safe : Independent G C) : count C ≤ count B := by
    have := count_mono le
    have := least C ⟨le,safe⟩
    omega
  exact ⟨B,inc,free,by have := best D sub ind; omega,best⟩

end Erdos151.Order67.Private41
