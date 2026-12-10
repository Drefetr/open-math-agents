import Order67PEmptyEightZeroPairK6
import Order67PEmptyEightBareSinglesTriples

/-! Witness extraction for a double root using its two retained pairs. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem zero_pair_double_discarded_triple
    {G : SimpleGraph (Fin 67)} {H J L M JL JM : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hup : Bare G u p)
    (hJ : G.IsIndepSet J) (hRet : bareContacts G (J \ H) u = 5)
    (hL : L.card = 2) (hM : M.card = 2) (hLM : Disjoint L M)
    (huL : u ∉ L) (huM : u ∉ M)
    (hKeep : L ∪ M ⊆ J)
    (hOther : ∀ z ∈ L ∪ M, z ∈ H ∧ spokes G H z = 8 ∧ p ≠ z ∧ ¬G.Adj z p)
    (huJL : u ∈ JL) (huJM : u ∈ JM) (hLJL : L ⊆ JL) (hMJM : M ⊆ JM)
    (hCapL : ∀ x ∉ H, bareContacts G JL x ≤ 2)
    (hCapM : ∀ x ∉ H, bareContacts G JM x ≤ 2) :
    ∃ x ∉ H, Bare G x u ∧ ∃ v ∈ L, Bare G x v ∧ ∃ w ∈ M, Bare G x w := by
  let C := ((lows H).filter (Bare G u)) \ (J \ H)
  have hC : C.card = 3 := eight_spoke_terminal_discards_three_bare_low_neighbors hu8 hRet
  have hRoot (x : Fin 67) (hx : x ∈ C) : x ∉ H ∧ Bare G x u := by
    obtain ⟨hxLow,hux⟩ := mem_filter.mp (mem_sdiff.mp hx).1
    exact ⟨(mem_sdiff.mp hxLow).2,⟨hux.1.symm,fun ⟨z,hzx,hzu⟩ => hux.2 ⟨z,hzu,hzx⟩⟩⟩
  have hMeet (z : Fin 67) (hz : z ∈ L ∪ M) : 0 < bareContacts G C z := by
    obtain ⟨hzH,hz8,hpz,hMiss⟩ := hOther z hz
    have hzu : z ≠ u := by
      intro h
      subst z
      exact (mem_union.mp hz).elim huL huM
    obtain ⟨x,hx,hzx⟩ := eight_spoke_other_selected_leaf_meets_discarded_spokes
      hG hNo14 hH hLow hSpokes hAlpha hP huH hu8 hpH hup hzH hzu hpz hMiss
      (noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP z hzH hz8)
      hJ (hKeep hz)
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hzx⟩⟩
  obtain ⟨x,hx,hxu,hTriple⟩ := four_retained_leaves_force_discarded_triple hL hM hLM hC
    (fun y hy => (hRoot y hy).2) hMeet
    (fun y hy => bare_leaf_pair_cap_from_retained_root huL huJL hLJL (hRoot y hy).2 (hCapL y (hRoot y hy).1))
    (fun y hy => bare_leaf_pair_cap_from_retained_root huM huJM hMJM (hRoot y hy).2 (hCapM y (hRoot y hy).1))
  exact ⟨x,(hRoot x hx).1,hxu,hTriple⟩

#print axioms zero_pair_double_discarded_triple
end Erdos151.Order67.ThirteenHighThirteen
