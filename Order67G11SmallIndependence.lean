import Order67Generalisation12SharedRoot
import Order67G11TriangleCoverage

/-! The retained cardinality is the independence number of the very same
triangle-free link used in the deletion and contact estimates. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph Generalisation12.Luna
open scoped Classical

variable {n s : Nat} {G : SimpleGraph (Fin n)} {v : Fin n} (X : SharedRoot G v s)

/-- Every upper bound on retention gives a comparison floor for the physical link. -/
theorem retained_triangle_floor {k : Nat} (hret : X.I.card ≤ k) (hk : k ≤ 13) :
    ∃ t, (triangleRow k)[G.degree v - bareDegree G v]? = some t ∧ t ≤ X.link.edgeFinset.card := by
  have ha : X.A.card ≤ k := by simpa only [X.image_eq,card_map] using hret
  obtain ⟨t,ht,he⟩ := triangle_graph_bound hk X.F X.tri
    (fun B hB => (X.mx B hB).trans ha)
  rw [marked_original_card] at ht
  rw [original_partition G v, Nat.add_sub_cancel_left]
  exact ⟨t,ht,he.trans_eq X.iso.card_edgeFinset_eq.symm⟩

theorem retained_triangle_supported (hk : X.I.card ≤ 13) :
    G.degree v - bareDegree G v < (triangleRow X.I.card).length := by
  obtain ⟨t,ht,_⟩ := retained_triangle_floor X le_rfl hk
  by_contra! h
  rw [List.getElem?_eq_none h] at ht
  contradiction

theorem retained_of_triangle_exclusion {k : Nat} (hk : k ≤ 13)
    (h : (triangleRow k).length ≤ G.degree v - bareDegree G v) :
    k + 1 ≤ X.I.card := by
  by_contra! hsmall
  obtain ⟨t,ht,_⟩ := retained_triangle_floor X (show X.I.card ≤ k by omega) hk
  rw [List.getElem?_eq_none h] at ht
  contradiction

theorem retained_ge_four (h : 9 ≤ G.degree v - bareDegree G v) : 4 ≤ X.I.card :=
  retained_of_triangle_exclusion X (k := 3) (by decide) ((by decide : (triangleRow 3).length ≤ 9).trans h)

theorem retained_ge_three (h : 6 ≤ G.degree v - bareDegree G v) : 3 ≤ X.I.card :=
  retained_of_triangle_exclusion X (k := 2) (by decide) ((by decide : (triangleRow 2).length ≤ 6).trans h)

#print axioms retained_triangle_floor
#print axioms retained_triangle_supported
#print axioms retained_of_triangle_exclusion
#print axioms retained_ge_four
#print axioms retained_ge_three
end Erdos151.Order67.G11
