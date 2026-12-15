import Order67G11ThreeAssignment

/-! An independent collection of outsiders needs at least as many
distinct endpoints as it has vertices. Otherwise replacing those
endpoints in the neighbourhood gives a larger safe set. -/
namespace Erdos151.Order67.G11.Three.Assignment
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67} {ends : Fin 67 → Finset (Fin 67)}
    (A : Assignment G v ends) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree v = 13)

private theorem outside {T : Finset (Fin 67)} (sub : T ⊆ coverOutsiders G v) :
    Disjoint (G.neighborFinset v) T :=
  disjoint_left.mpr fun _ hi ho => (mem_coverOutsiders.mp (sub ho)).2 ((G.mem_neighborFinset _ _).mp hi)

include h4 cap d

theorem swap_safe (T D : Finset (Fin 67)) (sub : T ⊆ coverOutsiders G v)
    (ok : ∀ x ∈ T, Safe G (insert x (G.neighborFinset v \ D)))
    (free : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) : T.card ≤ D.card := by
  let S := G.neighborFinset v \ D
  have old : Safe G (G.neighborFinset v) :=
    Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v
  have base : S ⊆ G.neighborFinset v := sdiff_subset
  have safe : Safe G (S ∪ T) := by
    constructor
    · intro a ha b hb c hc tri
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb <;>
        rcases mem_union.mp hc with hc|hc
      · exact old.1 a (base ha) b (base hb) c (base hc) tri
      · exact (ok c hc).1 a (mem_insert_of_mem ha)
          b (mem_insert_of_mem hb) c (mem_insert_self _ _) tri
      · exact (ok b hb).1 a (mem_insert_of_mem ha) b (mem_insert_self _ _)
          c (mem_insert_of_mem hc) tri
      · exact free b hb c hc tri.2.2
      · exact (ok a ha).1 a (mem_insert_self _ _) b (mem_insert_of_mem hb)
          c (mem_insert_of_mem hc) tri
      · exact free a ha c hc tri.2.1
      · exact free a ha b hb tri.1
      · exact free a ha b hb tri.1
    intro a ha b hb e
    rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
    · exact old.2 a (base ha) b (base hb) e
    · exact (ok b hb).2 a (mem_insert_of_mem ha) b (mem_insert_self _ _) e
    · exact (ok a ha).2 a (mem_insert_self _ _) b (mem_insert_of_mem hb) e
    · exact free a ha b hb e.1
  have z := cap _ safe
  rw [card_union_of_disjoint ((outside sub).mono_left base)] at z
  have size : (G.neighborFinset v).card = 13 := by rw [card_neighborFinset_eq_degree,d]
  have lost := card_le_card (inter_subset_left (s₁ := D) (s₂ := G.neighborFinset v))
  unfold S at z
  rw [card_sdiff] at z
  omega

include A

theorem swap (T D : Finset (Fin 67)) (sub : T ⊆ coverOutsiders G v)
    (del : ∀ x ∈ T, ends x ⊆ D)
    (free : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) : T.card ≤ D.card := by
  refine swap_safe h4 cap d T D sub ?_ free
  intro x hx
  refine safe_subset (A.safe x (sub hx)) (insert_subset_insert x ?_)
  exact fun y hy => mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1,
    fun he => (mem_sdiff.mp hy).2 (del x hx he)⟩

omit h4 cap d in
private theorem apart_self {x y : Fin 67} (hx : x ∈ coverOutsiders G v)
    (hy : y ∈ coverOutsiders G v) (e : ends x = ends y) : ¬G.Adj x y := by
  have mem := card_pos.mp (A.num x hx)
  exact A.apart x hx y hy (by rw [e,inter_self]; rwa [← e])

theorem single_unique {x y : Fin 67} (hx : x ∈ coverOutsiders G v)
    (hy : y ∈ coverOutsiders G v) (one : (ends x).card = 1) (e : ends x = ends y) : x = y := by
  by_contra ne
  have a := apart_self A hx hy e
  have limit := A.swap h4 cap d {x,y} (ends x) (insert_subset hx (singleton_subset_iff.mpr hy))
    (by simp [e])
    (by simp [a,show ¬G.Adj y x from fun adj => a adj.symm])
  rw [card_pair ne,one] at limit
  omega

#print axioms swap
#print axioms single_unique
end Erdos151.Order67.G11.Three.Assignment
