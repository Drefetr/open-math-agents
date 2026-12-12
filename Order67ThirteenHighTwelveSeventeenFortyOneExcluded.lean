import Order67ThirteenHighTwelveSeventeenFortyOneDouble
import Order67ThirteenHighTwelveCoherentTripleFibresDivisible

/-! The fourteen exterior vertices cannot realise the six contacts required by a 41-edge reservoir. -/
namespace Erdos151.Order67.SafeFiveSeventeen
open Finset SimpleGraph
open scoped Classical

theorem no_forty_one_edges {B : SimpleGraph (Fin 17)} (h : SafeFiveSeventeen B)
    (he : B.edgeFinset.card = 41) : False := by
  let E := exterior B
  let Z := E.filter (fun x => lowContacts B x = 0)
  let K := E.filter (fun x => lowContacts B x = 2)
  have hxL {x : Fin 17} (hx : x ∈ Z) : x ∉ degreeFour B := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hNone {x : Fin 17} (hx : x ∈ Z) (z : Fin 17) (hz : z ∈ degreeFour B) : ¬ B.Adj x z := by
    intro hadj
    have h0 := (mem_filter.mp hx).2
    have hp : 0 < lowContacts B x := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,hadj⟩⟩
    omega
  have hb {y : Fin 17} (hy : y ∉ degreeFour B) (hn : ∀ z ∈ degreeFour B, ¬ B.Adj y z) : y ∈ Z := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hy⟩,?_⟩
    exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun z hz => hn z (mem_filter.mp hz).1 (mem_filter.mp hz).2)
  have hdiv := AfterIsolation.coherent_triple_fibres_card_divisible Z (h.exteriorTriangle he)
    (fun _ hx => (h.exterior_triangle_spec he (hxL hx)).2)
    (fun _ hx _ hy => by
      obtain ⟨hL,hNo,_⟩ := h.exterior_zero_closed he (hxL hx) (hNone hx) hy
      exact hb hL hNo)
    (fun _ hx => (h.exterior_triangle_spec he (hxL hx)).1.2)
    (fun _ hx _ hy => (h.exterior_zero_closed he (hxL hx) (hNone hx) hy).2.2)
  obtain ⟨_,_,hCount,hK⟩ := h.exterior_counts he
  change Z.card = 8 + K.card at hCount
  change K.card ≤ 3 at hK
  obtain ⟨q,hq⟩ := hdiv
  exact h.forty_one_cannot_have_one_double he (show K.card = 1 by omega)

#print axioms no_forty_one_edges
end Erdos151.Order67.SafeFiveSeventeen
