import Order67ThirteenHighTwelveThreeMarkDegreeTwoLeaves

/-! Every grade-nine probe on the two-leaf face retains all marks and both old high neighbours. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem leaf_core_physical_support {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (hIrr : ∃ z ∈ H \ (H.filter fun z => spokes G H z = 8), bareContacts G H z ≠ 2)
    {x : Fin 67} (hx : x ∈ H) (hx9 : bareDegree G x = 9) :
    let M := H.filter (fun z => spokes G H z = 8)
    ∃ e : Endpoint G H (bareRow G x), e.lowExcess = 0 ∧ M ⊆ e.J ∧
      (∀ y ∈ H, Bare G x y → y ∈ e.J) ∧
      (((H \ M) ∩ e.J).filter (fun z => bareContacts G H z = 1)).card = 1 := by
  intro M
  obtain ⟨_,_,e,_,_,_,hk,_,_,hZero,hLeaf,_,hKeep,_⟩ :=
    three_mark_degree_two_root_leaves ctx hH ha h hm hDeg hIrr hx hx9
  have hmC : M.card = 3 := hm
  have hM : M ⊆ e.J := by
    have he := card_sdiff_add_card_inter M e.J
    rw [inter_comm] at he
    change (M \ e.J).card + e.markCount = M.card at he
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (show (M \ e.J).card = 0 by omega))
  exact ⟨e,hZero,hM,fun y hy hb => hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hb⟩,hy⟩),hLeaf⟩

#print axioms leaf_core_physical_support
end Erdos151.Order67.AfterIsolation
