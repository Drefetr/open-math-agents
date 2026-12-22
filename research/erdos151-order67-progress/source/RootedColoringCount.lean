import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open Finset
open scoped BigOperators

namespace Erdos151.RootedColoring

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- An edge whose endpoints are in the root and its nonneighbors must lie
entirely among the nonneighbors. -/
private theorem edge_both_in_outside (root : V) (outside : Finset V)
    (hnonadj : ∀ x ∈ outside, ¬ G.Adj root x) {e : Sym2 V}
    (he : e ∈ G.edgeFinset) (hinside : e.toFinset ⊆ insert root outside) :
    e.toFinset ⊆ outside := by
  have hroot : root ∉ e := by
    intro hr
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hr
    have hadj : G.Adj root y := SimpleGraph.mem_edgeFinset.mp he
    have hy : y ∈ insert root outside :=
      hinside (Sym2.mem_toFinset.mpr (by simp [Sym2.mem_iff]))
    rcases mem_insert.mp hy with h | h
    · exact hadj.ne h.symm
    · exact hnonadj y h hadj
  intro x hx
  rcases mem_insert.mp (hinside hx) with rfl | hxout
  · exact (hroot (Sym2.mem_toFinset.mp hx)).elim
  · exact hxout

/-- An edge contributes at most once to the degrees of the root and its
nonneighbors, except when both endpoints lie among those nonneighbors. -/
theorem sum_degrees_root_outside_le (root : V) (outside : Finset V)
    (hnonadj : ∀ x ∈ outside, ¬ G.Adj root x) :
    (∑ x ∈ insert root outside, G.degree x) ≤
      G.edgeFinset.card + outside.card.choose 2 := by
  classical
  let hits (e : Sym2 V) := (insert root outside).filter (fun x => x ∈ e)
  have hcount : (∑ x ∈ insert root outside, G.degree x) =
      ∑ e ∈ G.edgeFinset, (hits e).card := by
    simp only [hits, ← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter,
      Finset.card_filter]
    exact Finset.sum_comm
  have hfiber (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      (hits e).card ≤ 1 + if e.toFinset ⊆ outside then 1 else 0 := by
    have hsub : hits e ⊆ e.toFinset :=
      fun _ hx => Sym2.mem_toFinset.mpr (mem_filter.mp hx).2
    have htwo : e.toFinset.card = 2 := G.card_toFinset_mem_edgeFinset ⟨e, he⟩
    have hle : (hits e).card ≤ 2 := htwo ▸ card_le_card hsub
    by_cases hin : e.toFinset ⊆ outside
    · simpa only [if_pos hin] using hle
    · simp only [if_neg hin, Nat.add_zero]
      by_contra! hlarge
      have heq := eq_of_subset_of_card_le hsub (show e.toFinset.card ≤ (hits e).card by omega)
      exact hin (edge_both_in_outside G root outside hnonadj he
        (heq ▸ (filter_subset _ _)))
  rw [hcount]
  calc
    (∑ e ∈ G.edgeFinset, (hits e).card) ≤
      ∑ e ∈ G.edgeFinset, (1 + if e.toFinset ⊆ outside then 1 else 0) := sum_le_sum hfiber
    _ = G.edgeFinset.card + (G.induce (outside : Set V)).edgeFinset.card := by
      rw [sum_add_distrib, ← Finset.card_filter, G.card_filter_edgeFinset_toFinset_subset]
      simp
    _ ≤ _ := Nat.add_le_add_left (by
      simpa using (G.induce (outside : Set V)).card_edgeFinset_le_card_choose_two) _

/-- After peeling outside vertices of degrees one through seven, at most
three active nonneighbors of the root can remain in a graph of at most 28 edges. -/
theorem terminal_outside_card_le (root : V) (outside : Finset V)
    (houtside : ∀ x, x ∈ outside ↔ x ≠ root ∧ ¬ G.Adj root x ∧ ∃ y, G.Adj x y)
    (houtdegree : ∀ x ∈ outside, G.degree x = 8) (hedges : G.edgeFinset.card ≤ 28) :
    outside.card ≤ 3 := by
  classical
  have hroot : root ∉ outside := fun h => ((houtside root).mp h).1 rfl
  have hnonadj : ∀ x ∈ outside, ¬ G.Adj root x :=
    fun x hx => ((houtside x).mp hx).2.1
  have hdegrees : (∑ x ∈ outside, G.degree x) = 8 * outside.card := by
    rw [sum_congr rfl houtdegree]
    simp [Nat.mul_comm]
  have hsum : 8 * outside.card ≤ 2 * G.edgeFinset.card := by
    rw [← hdegrees, ← G.sum_degrees_eq_twice_card_edges]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have hbound := sum_degrees_root_outside_le G root outside hnonadj
  rw [sum_insert hroot, hdegrees] at hbound
  by_contra! hk
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < outside.card)
  have hins : insert x (G.neighborFinset x) ⊆ G.neighborFinset root ∪ outside := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_union_right _ hx
    · have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
      have hyroot : y ≠ root := fun h => hnonadj x hx (h ▸ hxy.symm)
      by_cases hry : G.Adj root y
      · exact mem_union_left _ ((G.mem_neighborFinset root y).mpr hry)
      · exact mem_union_right _ ((houtside y).mpr ⟨hyroot, hry, x, hxy.symm⟩)
  have hlarge := (card_le_card hins).trans (card_union_le (G.neighborFinset root) outside)
  rw [card_insert_of_notMem (by simp), G.card_neighborFinset_eq_degree,
    G.card_neighborFinset_eq_degree, houtdegree x hx] at hlarge
  have hcases : outside.card = 4 ∨ outside.card = 5 ∨ outside.card = 6 ∨ outside.card = 7 :=
    by omega
  rcases hcases with h | h | h | h <;> rw [h] at hbound hlarge
  · rw [show (4 : ℕ).choose 2 = 6 by decide] at hbound
    omega
  · rw [show (5 : ℕ).choose 2 = 10 by decide] at hbound
    omega
  · rw [show (6 : ℕ).choose 2 = 15 by decide] at hbound
    omega
  · rw [show (7 : ℕ).choose 2 = 21 by decide] at hbound
    omega

end Erdos151.RootedColoring
