import Order67Generalisation14LinkBipartite
import Order67Generalisation14RestoreBipartite
import Order67Generalisation14DegreeEightAdapter
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! On fourteen active vertices, every large link in a minimal Ramsey core is bipartite. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph RootedColoring G11Core
open scoped Classical

theorem fifteen_of_critical {n : Nat} (Q : SimpleGraph (Fin n)) (h4 : Q.CliqueFree 4)
    (hQ : NoGoodColour Q) (h8 : ∀ v∈active Q, 8≤Q.degree v)
    (hm : ∀ J : SimpleGraph (Fin n), J≤Q → J.edgeFinset.card<Q.edgeFinset.card →
      ∃ c, GoodEdgeColoring J c) :
    15≤(active Q).card := by
  classical
  by_contra! small
  have large : ∃ a, 9≤Q.degree a := by
    by_contra! low
    exact hQ (goodEdgeColoring_of_degree_eight Q h4 (fun x => Nat.le_of_lt_succ (low x)))
  obtain ⟨a,ha⟩ := large
  let N := Q.neighborFinset a
  have mem (z : Fin n) (hz : z∈N) := (Q.mem_neighborFinset a z).mp hz
  have hmin (z : Fin n) (hz : 0<Q.degree z) := h8 z (mem_filter.mpr ⟨mem_univ _,hz⟩)
  obtain ⟨f,hf⟩ := link_bipartite_of_misses Q N (by simpa [N] using ha)
    (fun x hx y hy z hz xy xz => no_adj_on_common_pair h4 (mem x hx) (mem y hy) xy (mem z hz) xz)
    (fun x hx y hy xy u hu v hv =>
      link_misses_form_clique Q h4 hQ hmin (by omega) a x y ha (mem x hx) (mem y hy) xy
        u v (mem u hu) (mem v hv))
  have lt : (Q.deleteIncidenceSet a).edgeFinset.card<Q.edgeFinset.card := by
    rw [Q.card_edgeFinset_deleteIncidenceSet]
    have := Q.degree_le_card_edgeFinset (v:=a)
    omega
  obtain ⟨c,hc⟩ := hm _ (Q.deleteIncidenceSet_le a) (by
    convert! lt using 1 <;> congr 3 <;> apply Subsingleton.elim)
  exact hQ (restore_bipartite Q a f hf c hc)

theorem sixty_one_edges_of_ramsey_core {n : Nat} (Q : SimpleGraph (Fin n)) (hQ : Q.CliqueFree 4)
    (hR : NoGoodColour Q) (ha : 15≤(G11Core.active Q).card)
    (h8 : ∀ v∈G11Core.active Q, 8≤Q.degree v) :
    61≤Q.edgeFinset.card ∧ ∃ v∈G11Core.active Q, 9≤Q.degree v := by
  classical
  have high : ∃ v, 9≤Q.degree v := by
    by_contra! small
    exact hR (goodEdgeColoring_of_degree_eight Q hQ (fun v => Nat.le_of_lt_succ (small v)))
  obtain ⟨v,hv⟩ := high
  have hm : v∈G11Core.active Q := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let S := (G11Core.active Q).erase v
  have lower := sum_le_sum (s:=S) (f:=fun _ => 8) (g:=fun x => Q.degree x) (fun x hx => h8 x (mem_of_mem_erase hx))
  rw [sum_const,smul_eq_mul] at lower
  have eq := sum_erase_add (G11Core.active Q) (fun x => Q.degree x) hm
  have up := sum_le_sum_of_subset_of_nonneg (f:=fun x => Q.degree x) (subset_univ (G11Core.active Q)) (fun _ _ _ => Nat.zero_le _)
  rw [Q.sum_degrees_eq_twice_card_edges] at up
  have sc : S.card=(G11Core.active Q).card-1 := card_erase_of_mem hm
  change (∑ x∈S,Q.degree x)+Q.degree v=_ at eq
  exact ⟨by omega,v,hm,hv⟩

#print axioms fifteen_of_critical
#print axioms sixty_one_edges_of_ramsey_core
end Erdos151.Order67.G14
