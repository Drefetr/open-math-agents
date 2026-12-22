import Order67PEmptyEightMixedZeroPairTerminalShape

/-! Discarded-low witnesses for the two other double-centre leaf pairs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem four_retained_leaves_force_discarded_triple
    {G : SimpleGraph (Fin 67)} {L M C : Finset (Fin 67)} {u : Fin 67}
    (hL : L.card = 2) (hM : M.card = 2) (hLM : Disjoint L M) (hC : C.card = 3)
    (hRoot : ∀ x ∈ C, Bare G x u)
    (hMeet : ∀ w ∈ L ∪ M, 0 < bareContacts G C w)
    (hLcap : ∀ x ∈ C, bareContacts G L x ≤ 1)
    (hMcap : ∀ x ∈ C, bareContacts G M x ≤ 1) :
    ∃ x ∈ C, Bare G x u ∧ ∃ v ∈ L, Bare G x v ∧ ∃ w ∈ M, Bare G x w := by
  have h4 : (L ∪ M).card = 4 := by rw [card_union_of_disjoint hLM,hL,hM]
  by_contra! hn
  apply four_leaves_cannot_route_through_three_discarded_lows h4 hC hMeet
  intro x hx
  have hSum : bareContacts G (L ∪ M) x = bareContacts G L x + bareContacts G M x := by
    change ((L ∪ M).filter (Bare G x)).card = (L.filter (Bare G x)).card + (M.filter (Bare G x)).card
    rw [filter_union,card_union_of_disjoint (hLM.mono (filter_subset _ _) (filter_subset _ _))]
  by_contra! hh
  have hLp : 0 < bareContacts G L x := by have := hMcap x hx; omega
  have hMp : 0 < bareContacts G M x := by have := hLcap x hx; omega
  obtain ⟨v,hv⟩ := card_pos.mp hLp
  obtain ⟨w,hw⟩ := card_pos.mp hMp
  exact hn x hx (hRoot x hx) v (mem_filter.mp hv).1 (mem_filter.mp hv).2 w (mem_filter.mp hw).1 (mem_filter.mp hw).2

open Classical in
theorem bare_leaf_pair_cap_from_retained_root
    {G : SimpleGraph (Fin 67)} {L J : Finset (Fin 67)} {u x : Fin 67}
    (hu : u ∉ L) (huJ : u ∈ J) (hLJ : L ⊆ J) (hxu : Bare G x u)
    (hCap : bareContacts G J x ≤ 2) : bareContacts G L x ≤ 1 := by
  have hSub : insert u (L.filter (Bare G x)) ⊆ J.filter (Bare G x) :=
    insert_subset (mem_filter.mpr ⟨huJ,hxu⟩) (filter_subset_filter _ hLJ)
  have hCard := card_le_card hSub
  rw [card_insert_of_notMem (fun h => hu (mem_filter.mp h).1)] at hCard
  change bareContacts G L x + 1 ≤ bareContacts G J x at hCard
  omega

#print axioms four_retained_leaves_force_discarded_triple
#print axioms bare_leaf_pair_cap_from_retained_root
end Erdos151.Order67.ThirteenHighThirteen
