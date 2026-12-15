import Order67G11LeafSelect

/-! Select an incident edge whose other two triangle edges have
different colours. No two selected vertices are in the same triangle. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n}

variable (G : SimpleGraph (Fin n)) (e : V ↪ Fin n)
  (c : V → V → Bool)

noncomputable def surviving : Finset V := univ.filter fun x =>
  e x ∈ leaves G ∧ 2 ≤ ((nonbareGraph G e).neighborFinset x).card

noncomputable def untouched : Finset V := (surviving G e).filter fun x =>
  ∀ y, (nonbareGraph G e).Adj x y → e y ∉ stars G

theorem leaf_triangle (x : V) (hx : x ∈ surviving G e) :
    ∃ y z, (nonbareGraph G e).Adj x y ∧ (nonbareGraph G e).Adj x z ∧
    (nonbareGraph G e).Adj y z ∧ ((nonbareGraph G e).neighborFinset x).card = 2 := by
  obtain ⟨hl,hn⟩ := (mem_filter.mp hx).2
  obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp hn
  have a := (mem_neighborFinset _ _ _).mp hy
  have b := (mem_neighborFinset _ _ _).mp hz
  obtain ⟨w,xw,yw⟩ := a.2
  let M := markedGraph (labelOriginal G)
  have row : ∀ j, (nonbareGraph G e).Adj x j → M.Adj (e x) (e j) := by
    intro j h
    rw [show M = nonbareGraph G (Function.Embedding.refl _) from marked_original_eq_nonbare G]
    exact h
  have eq' : ({e y,e z} : Finset _) = univ.filter (M.Adj (e x)) := by
    have c : (univ.filter (M.Adj (e x))).card = 2 :=
      (insideMarked_univ G (e x)).trans (mem_leaves.mp hl)
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_insert,mem_singleton] at hu
      rcases hu with rfl|rfl
      · exact mem_filter.mpr ⟨mem_univ _,row y a⟩
      · exact mem_filter.mpr ⟨mem_univ _,row z b⟩
    rw [c]; simp [e.injective.ne ne]
  have mw : M.Adj (e x) w := ⟨xw,fun bad => bad.2 ⟨e y,a.1.symm,yw⟩⟩
  have hw := mem_filter.mpr ⟨mem_univ w,mw⟩
  rw [← eq'] at hw
  have we : w = e z := mem_singleton.mp ((mem_insert.mp hw).resolve_left yw.ne.symm)
  rw [we] at yw
  refine ⟨y,z,a,b,⟨yw,⟨e x,a.1.symm,b.1.symm⟩⟩,le_antisymm ?_ hn⟩
  have sub : (nonbareGraph G e).neighborFinset x ⊆ ({y,z} : Finset V) := by
    intro i hi
    have h := mem_filter.mpr ⟨mem_univ (e i),row i ((mem_neighborFinset _ _ _).mp hi)⟩
    rw [← eq'] at h
    simpa using h
  simpa [ne] using card_le_card sub

structure LeafPlan where
  A : Finset V
  sub : A ⊆ untouched G e
  ind : (nonbareGraph G e).IsIndepSet A
  size : (untouched G e).card ≤ 3*A.card
  pick : V → V
  adj : ∀ x ∈ A, (nonbareGraph G e).Adj x (pick x)
  split : ∀ x ∈ A, ∀ z, (nonbareGraph G e).Adj x z →
    (nonbareGraph G e).Adj (pick x) z → c x z ≠ c (pick x) z

theorem leaf_plan (hc : GoodEdgeColoring (nonbareGraph G e) c) :
    Nonempty (LeafPlan G e c) := by
  obtain ⟨A,sub,ind,size⟩ := leaf_representatives (nonbareGraph G e) (untouched G e)
    (fun x hx => by
      obtain ⟨_,_,_,_,_,h⟩ := leaf_triangle G e x (mem_filter.mp hx).1
      exact h.le)
  have pair (x : V) (hx : x ∈ A) : ∃ y z, (nonbareGraph G e).Adj x y ∧
      (nonbareGraph G e).Adj x z ∧ (nonbareGraph G e).Adj y z ∧ c x z ≠ c y z := by
    obtain ⟨y,z,a,b,f,_⟩ := leaf_triangle G e x (mem_filter.mp (sub hx)).1
    by_cases diff : c x z = c y z
    · exact ⟨z,y,b,a,f.symm,fun bad =>
        hc.2 x y z a f b.symm ⟨bad.trans (hc.1 z y),diff.symm.trans (hc.1 x z)⟩⟩
    exact ⟨y,z,a,b,f,diff⟩
  choose! p z ha hb hf diff using pair
  refine ⟨⟨A,sub,ind,size,p,ha,?_⟩⟩
  intro x hx w a b
  have hl := (mem_filter.mp (mem_filter.mp (sub hx)).1).2.1
  have we := e.injective (leaf_common_unique hl (ha x hx).1 a.1 b.1 (hb x hx).1 (hf x hx).1)
  rw [we]
  exact diff x hx

#print axioms leaf_plan
end Erdos151.Order67.G11Core
