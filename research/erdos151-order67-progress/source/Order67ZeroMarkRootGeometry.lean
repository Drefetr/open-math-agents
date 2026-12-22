import Order67ZeroMarkRootLabel
import Mathlib.Combinatorics.SimpleGraph.Clique

/-! Rooted high-graph decomposition used in the finite census. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Labels outside the root and its first `h` neighbors. -/
def zeroMarkRootOutside (h : Nat) : Finset (Fin 14) :=
  univ.filter fun i => h ≤ i.val ∧ i ≠ 13

/-- The outside neighbors of a first-`h` root neighbor. -/
noncomputable def zeroMarkRootMask (G : SimpleGraph (Fin n)) (e : Fin 14 ↪ Fin n)
    (h : Nat) (i : Fin 14) : Finset (Fin 14) := by
  classical
  exact (zeroMarkRootOutside h).filter fun j => Bare G (e i) (e j)

private theorem zeroMarkBareSymm {u v : Fin n} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

/-- The root's bare neighbors form an ordinary independent set. -/
theorem zero_mark_root_neighbors_independent
    (e : Fin 14 ↪ Fin n) (h : Nat)
    (hRoot : ∀ i : Fin 14, Bare G (e 13) (e i) ↔ i.val < h) :
    ∀ i j : Fin 14, i.val < h → j.val < h → ¬ G.Adj (e i) (e j) := by
  intro i j hi hj hij
  have hri := (hRoot i).mpr hi
  have hrj := (hRoot j).mpr hj
  exact hri.2 ⟨e j, hrj.1.symm, hij.symm⟩

/-- Bare adjacency has no triangles, in particular on the outside labels. -/
theorem zero_mark_root_outside_triangle_free
    (e : Fin 14 ↪ Fin n) (h : Nat) :
    ∀ i ∈ zeroMarkRootOutside h, ∀ j ∈ zeroMarkRootOutside h,
      ∀ k ∈ zeroMarkRootOutside h,
      Bare G (e i) (e j) → Bare G (e j) (e k) → ¬ Bare G (e i) (e k) := by
  intro i _ j _ k _ hij hjk hik
  exact hij.2 ⟨e k, hik.1.symm, hjk.1.symm⟩

open Classical in
/-- Each root-neighbor's outside mask is independent even for ordinary
adjacency, hence also in the outside bare graph. -/
theorem zero_mark_root_mask_independent
    (e : Fin 14 ↪ Fin n) (h : Nat) (i : Fin 14) :
    ∀ j ∈ zeroMarkRootMask G e h i, ∀ k ∈ zeroMarkRootMask G e h i,
      ¬ G.Adj (e j) (e k) := by
  intro j hj k hk hjk
  have hij := (mem_filter.mp hj).2
  have hik := (mem_filter.mp hk).2
  exact hij.2 ⟨e k, hik.1.symm, hjk.symm⟩

open Classical in
/-- The outside graph and the ordered masks determine every rooted bare
edge; edges between two root neighbors are absent. -/
theorem zero_mark_root_edges_reconstructed
    (e : Fin 14 ↪ Fin n) (h : Nat)
    (hRoot : ∀ i : Fin 14, Bare G (e 13) (e i) ↔ i.val < h)
    (i j : Fin 14) :
    Bare G (e i) (e j) ↔
      (i = 13 ∧ j.val < h) ∨ (j = 13 ∧ i.val < h) ∨
      (i ∈ zeroMarkRootOutside h ∧ j ∈ zeroMarkRootOutside h ∧ Bare G (e i) (e j)) ∨
      (i.val < h ∧ j ∈ zeroMarkRootMask G e h i) ∨
      (j.val < h ∧ i ∈ zeroMarkRootMask G e h j) := by
  constructor
  · intro hij
    by_cases hi : i = 13
    · subst i
      exact Or.inl ⟨rfl, (hRoot j).mp hij⟩
    by_cases hj : j = 13
    · subst j
      exact Or.inr (Or.inl ⟨rfl, (hRoot i).mp (zeroMarkBareSymm hij)⟩)
    by_cases hiFirst : i.val < h
    · by_cases hjFirst : j.val < h
      · exact False.elim (zero_mark_root_neighbors_independent e h hRoot i j hiFirst hjFirst hij.1)
      · have hjOut : j ∈ zeroMarkRootOutside h := by
          simp [zeroMarkRootOutside, hj, show h ≤ j.val by omega]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hiFirst, mem_filter.mpr ⟨hjOut, hij⟩⟩)))
    · have hiOut : i ∈ zeroMarkRootOutside h := by
        simp [zeroMarkRootOutside, hi, show h ≤ i.val by omega]
      by_cases hjFirst : j.val < h
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hjFirst,
          mem_filter.mpr ⟨hiOut, zeroMarkBareSymm hij⟩⟩)))
      · have hjOut : j ∈ zeroMarkRootOutside h := by
          simp [zeroMarkRootOutside, hj, show h ≤ j.val by omega]
        exact Or.inr (Or.inr (Or.inl ⟨hiOut, hjOut, hij⟩))
  · intro hEdge
    rcases hEdge with ⟨rfl, hj⟩ | ⟨rfl, hi⟩ | ⟨_, _, hij⟩ | ⟨_, hj⟩ | ⟨_, hi⟩
    · exact (hRoot j).mpr hj
    · exact zeroMarkBareSymm ((hRoot i).mpr hi)
    · exact hij
    · exact (mem_filter.mp hj).2
    · exact zeroMarkBareSymm ((mem_filter.mp hi).2)

end Erdos151.Order67
