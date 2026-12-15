import Order67G11LeafBase

/-! Choose a disjoint family of private triangles, each representing at
most three marked degree-two vertices. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12
open scoped Classical

variable {n : Nat} {V : Type} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph (Fin n)} {e : V ↪ Fin n}

theorem leaf_representatives (M : SimpleGraph V) (F : Finset V)
    (small : ∀ x ∈ F, (M.neighborFinset x).card ≤ 2) :
    ∃ A : Finset V, A ⊆ F ∧ M.IsIndepSet A ∧ F.card ≤ 3*A.card := by
  let C := F.powerset.filter fun t : Finset V => M.IsIndepSet t
  have start : ∅ ∈ C := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp⟩
  obtain ⟨A,ha,hmax⟩ := exists_max_image C card ⟨_,start⟩
  obtain ⟨sub,ind⟩ := mem_filter.mp ha
  replace sub := mem_powerset.mp sub
  let P := fun x => insert x (M.neighborFinset x)
  have cov : F ⊆ A.biUnion P := by
    intro y hy
    by_cases yes : y ∈ A
    · exact mem_biUnion.mpr ⟨y,yes,mem_insert_self _ _⟩
    by_contra no
    have notadj (x) (hx : x ∈ A) : ¬M.Adj x y := fun a =>
      no (mem_biUnion.mpr ⟨x,hx,mem_insert_of_mem ((M.mem_neighborFinset x _).mpr a)⟩)
    have larger : insert y A ∈ C := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hy sub),?_⟩
      intro x hx z hz ne xz
      rcases mem_insert.mp hx with rfl | hx'
      · rcases mem_insert.mp hz with rfl | hz
        · exact ne rfl
        exact notadj _ hz xz.symm
      rcases mem_insert.mp hz with rfl | hz
      · exact notadj _ hx' xz
      exact ind hx' hz ne xz
    have := hmax _ larger
    rw [card_insert_of_notMem yes] at this
    omega
  refine ⟨A,sub,ind,(card_le_card cov).trans (card_biUnion_le.trans ?_)⟩
  calc
    _ ≤ ∑ _ ∈ A, (3 : Nat) := sum_le_sum fun x hx =>
      (card_insert_le _ _).trans (Nat.add_le_add_right (small x (sub hx)) 1)
    _ = _ := by rw [sum_const,smul_eq_mul,mul_comm]

theorem leaf_common_unique {x y a b : Fin n} (hx : x ∈ leaves G)
    (xy : G.Adj x y) (xa : G.Adj x a) (ya : G.Adj y a)
    (xb : G.Adj x b) (yb : G.Adj y b) : a=b := by
  let M := markedGraph (labelOriginal G)
  have mx : M.Adj x y := ⟨xy,fun bad => bad.2 ⟨a,xa.symm,ya.symm⟩⟩
  have ma : M.Adj x a := ⟨xa,fun bad => bad.2 ⟨y,xy.symm,ya⟩⟩
  have mb : M.Adj x b := ⟨xb,fun bad => bad.2 ⟨y,xy.symm,yb⟩⟩
  have sub : ({y,a,b} : Finset _) ⊆ univ.filter (M.Adj x) := by
    intro z hz
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    simp only [mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl <;> assumption
  have t := card_le_card sub
  change _ ≤ insideMarked G univ x at t
  rw [insideMarked_univ,mem_leaves.mp hx] at t
  by_contra ne
  simp [ya.ne,yb.ne,ne] at t

theorem leaf_not_thick {x y : Fin n} (hx : x ∈ leaves G) (adj : G.Adj x y) :
    ¬ thick G x y := by
  rintro ⟨a,b,h,xa,ya,xb,yb⟩
  exact h (leaf_common_unique hx adj xa ya xb yb)

#print axioms leaf_representatives
#print axioms leaf_common_unique
end Erdos151.Order67.G11Core
