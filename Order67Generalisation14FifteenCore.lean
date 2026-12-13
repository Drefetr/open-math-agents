import Order67Generalisation14LinkBipartite
import Order67Generalisation14RestoreBipartite
import Order67Generalisation14CriticalCore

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

#print axioms fifteen_of_critical
end Erdos151.Order67.G14
