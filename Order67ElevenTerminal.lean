import Order67PrivateGroups

/-!
# Graph consequence of the exceptional eleven-anchor residual pattern

The eleven-anchor replay reports one remaining ordinary-link pattern: five residual vertices
and two of the eleven independent anchors meeting the whole residual. This module proves the
graph consequence without any enumeration, catalogue, packing-floor or high-count assumption.

It does not establish that every graph configuration is encoded by the replay. That graph-to-
encoding and exhaustive-replay bridge remains a separate obligation.
-/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- A five-vertex residual supported on two independent anchors replaces those anchors.
Only the first anchor must meet the whole residual; the second need not do so. The shared
neighbor and `K₄`-freeness derive the triangle-free premise of the existing replacement lemma. -/
theorem safe_fourteen_of_eleven_residual_supported_on_two_anchors
    {I R : Finset (Fin n)} {u v : Fin n}
    (hK4 : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n))) (hIcard : I.card = 11)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R) (hRcard : R.card = 5)
    (hlink : ∀ r ∈ R, G.Adj u r)
    (hsupport : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v) :
    Safe G (((I.erase u).erase v) ∪ R) ∧ (((I.erase u).erase v) ∪ R).card = 14 := by
  have htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3 := by
    intro S hS hclique
    exact hK4 _ (hclique.insert (a := u) (fun r hr => hlink r (hS hr)))
  apply safe_fourteen_of_erase_two_and_link hI hIcard hu hv hne hIR hRcard htriangle hlink
  intro a ha r hr har
  have hau : a ≠ u := (mem_erase.mp (mem_erase.mp ha).2).1
  have hav : a ≠ v := (mem_erase.mp ha).1
  have haI : a ∈ I := mem_of_mem_erase (mem_of_mem_erase ha)
  rcases hsupport a haI r hr har with h | h
  · exact hau h
  · exact hav h

/-- The exact ordinary-link pattern emitted by the replay forces a safe fourteen-set.
This is a graph-level consequence of the pattern, not a certificate of replay coverage. -/
theorem safe_fourteen_of_eleven_two_full_links
    {I R : Finset (Fin n)} {u v : Fin n}
    (hK4 : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n))) (hIcard : I.card = 11)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R) (hRcard : R.card = 5)
    (hpattern : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r ↔ a = u ∨ a = v) :
    ∃ S, S.card = 14 ∧ Safe G S := by
  have hlink : ∀ r ∈ R, G.Adj u r := by
    intro r hr
    exact (hpattern u hu r hr).mpr (Or.inl rfl)
  have hsupport : ∀ a ∈ I, ∀ r ∈ R, G.Adj a r → a = u ∨ a = v := by
    intro a ha r hr har
    exact (hpattern a ha r hr).mp har
  obtain ⟨hSafe, hCard⟩ := safe_fourteen_of_eleven_residual_supported_on_two_anchors
    hK4 hI hIcard hu hv hne hIR hRcard hlink hsupport
  exact ⟨_, hCard, hSafe⟩

/-- A graph without a safe fourteen-set cannot realize the replay's exceptional pattern. -/
theorem no_eleven_two_full_links_of_no_safe_fourteen
    {I R : Finset (Fin n)} {u v : Fin n}
    (hK4 : G.CliqueFree 4) (hI : G.IsIndepSet (I : Set (Fin n))) (hIcard : I.card = 11)
    (hu : u ∈ I) (hv : v ∈ I) (hne : u ≠ v) (hIR : Disjoint I R) (hRcard : R.card = 5)
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) :
    ¬ (∀ a ∈ I, ∀ r ∈ R, G.Adj a r ↔ a = u ∨ a = v) := by
  intro hpattern
  obtain ⟨S, hCard, hSafe⟩ := safe_fourteen_of_eleven_two_full_links
    hK4 hI hIcard hu hv hne hIR hRcard hpattern
  exact hNoSafe ⟨S, by omega, hSafe⟩

end Erdos151.Order67
