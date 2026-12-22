import Order67Generalisation12ChildHighCapLuna

/-! Exact first-order child profile, including the marked-link sizes four and five. -/

namespace Erdos151.Order67.Generalisation12.Luna

open Finset SimpleGraph
open scoped Classical

/-- If the marked link has at most five vertices at independence two, and at most two vertices
at independence one, then order 55 forces the root to have bare degree at least eight. -/
theorem q55_bare_degree_profile
    {d b h k : Nat}
    (hd : d ≤ 13) (hb : b ≤ 10) (hdb : d = b + h)
    (hzero : h = 0 → k = 0) (hone : h ≠ 1)
    (hk2 : 2 ≤ h → 1 ≤ k) (hk3 : 3 ≤ h → 2 ≤ k)
    (hLinkOne : k ≤ 1 → h ≤ 2) (hLinkTwo : k ≤ 2 → h ≤ 5)
    (hOrder : 66 - d + k = 55) :
    (d = 12 ∧ b = 10 ∧ h = 2 ∧ k = 1) ∨
      (d = 13 ∧ 8 ≤ b ∧ b ≤ 10 ∧ 3 ≤ h ∧ h ≤ 5 ∧ k = 2) := by
  have hdk : d = 11 + k := by omega
  by_cases h0 : h = 0
  · have hk : k = 0 := hzero h0
    have hd11 : d = 11 := by omega
    omega
  · have hge2 : 2 ≤ h := by omega
    have hklo : 1 ≤ k := hk2 hge2
    have hkhi : k ≤ 2 := by omega
    have hLink : h ≤ 5 := hLinkTwo hkhi
    have hdCases : d = 12 ∨ d = 13 := by omega
    rcases hdCases with rfl | rfl
    · have hkEq : k = 1 := by omega
      have hh : h ≤ 2 := hLinkOne (by omega)
      have hhEq : h = 2 := by omega
      left
      omega
    · have hkEq : k = 2 := by omega
      have hhLo : 3 ≤ h := by omega
      right
      omega

/-- Every q=55 case has a high root, including b=8 and b=9. Deleting that root therefore
reduces a parent high cap of thirteen to twelve; no h≤3 restriction is imposed. -/
theorem q55_root_deletion_child_high_cap12
    {V : Type*} [Fintype V] [DecidableEq V]
    (L : LabelledGraph V) [DecidableRel L.graph.Adj]
    [DecidableRel L.forbidden.Adj] (v : V) (I : Finset V)
    (b d h k : Nat)
    (hForbidden : L.forbidden.degree v = b)
    (hI : I ⊆ L.graph.neighborFinset v)
    (hd : d ≤ 13) (hb : b ≤ 10) (hdb : d = b + h)
    (hzero : h = 0 → k = 0) (hone : h ≠ 1)
    (hk2 : 2 ≤ h → 1 ≤ k) (hk3 : 3 ≤ h → 2 ≤ k)
    (hLinkOne : k ≤ 1 → h ≤ 2) (hLinkTwo : k ≤ 2 → h ≤ 5)
    (hOrder : 66 - d + k = 55)
    (hH : highCount L ≤ 13) :
    highCount (induceLabelled L (rootDeletionVertices L.graph v I)) ≤ 12 := by
  have hProfile := q55_bare_degree_profile hd hb hdb hzero hone hk2 hk3
    hLinkOne hLinkTwo hOrder
  have hb8 : 8 ≤ b := by
    rcases hProfile with ⟨_, hEq, _, _⟩ | ⟨_, hLo, _, _, _, _⟩ <;> omega
  have hv : 6 ≤ L.forbidden.degree v := by rw [hForbidden]; omega
  exact high_root_child_has_high_cap12 L v I hI hv hH

#print axioms q55_bare_degree_profile
#print axioms q55_root_deletion_child_high_cap12

end Erdos151.Order67.Generalisation12.Luna
