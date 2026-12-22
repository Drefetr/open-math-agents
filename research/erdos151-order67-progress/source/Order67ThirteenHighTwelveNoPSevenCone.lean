import Order67ThirteenHighTwelveNoPSevenConeMaximum

/-! A high missing an eight-spoke row persists in the maximal cone extension. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_no_p_seven_cone_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h7 : (H.filter fun y => spokes G H y = 8).card = 7)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hMiss : ∀ l ∈ (lows H).filter (Bare G u), ¬ G.Adj v l) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧
      EnlargementChain (insert v ((lows H).filter (Bare G u))) J 3 ∧ v ∈ J ∧
      (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 := by
  let C := (lows H).filter (Bare G u)
  let K := insert v C
  have hC8 : C.card = 8 := hu8
  have hCL (l : Fin 67) (hl : l ∈ C) : l ∉ H := (mem_sdiff.mp (mem_filter.mp hl).1).2
  have hvNotC : v ∉ C := fun h => hCL v h hv
  have hK9 : K.card = 9 := by
    change (insert v C).card = 9
    rw [card_insert_of_notMem hvNotC,hC8]
  have hKH : K ∩ H = {v} := by
    ext x
    simp only [K,mem_inter,mem_insert,mem_singleton]
    exact ⟨fun h => h.1.resolve_right (fun hx => hCL x hx h.2),fun h => ⟨Or.inl h,h.symm ▸ hv⟩⟩
  have hK1 : (K ∩ H).card = 1 := by rw [hKH,card_singleton]
  have hK : G.IsIndepSet K := indep_insert_of_misses (bareNeighbors_independent G (lows H) u) hMiss
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hK
  have hJTop := hJ.card_le_indepNum.trans_eq hAlpha
  have hJSize : J.card = 9 + m := by rw [(enlargement_chain_bounds hChain).1,hK9]
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hRet := enlargement_chain_retains_lows hChain (show (∅ : Finset (Fin 67)) ⊆ K from empty_subset _)
    (show C ⊆ K from subset_insert _ _) (disjoint_empty_left C)
  simp [hC8] at hRet
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := fun l hl =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hl).2,hCL l (mem_inter.mp hl).1⟩,
      (mem_filter.mp (mem_inter.mp hl).1).2⟩
  have hContact := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hContact
  have hRetJ : 8 ≤ bareContacts G (J \ H) u + m := by omega
  have hJ12 : J.card = 12 := by
    by_contra h12
    rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h | h | h
    · let U := H.filter fun y => spokes G H y = 8
      have hJ1 : (J ∩ H).card ≤ 1 := by omega
      have hR8 : 8 ≤ bareContacts G (J \ H) u := by omega
      have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
      have hFloor : 52 ≤ effective G J := effective_floor_at_local_nine ctx.fourFree ctx.no14 hJ hLocal h
      have hCap := rank_twelve_no_p_large_eight_spoke_local_raw_bound ctx hH hAlpha hP hJ huH hu8 huJ hFloor
      change (∑ x ∈ J, bareDegree G x) + 52 + U.card + bareContacts G (J \ H) u ≤
        10 * J.card + 27 + 5 * (J ∩ H).card + (J ∩ U).card at hCap
      rw [show U.card = 7 from h7,h] at hCap
      have hK := card_le_card (show J ∩ U ⊆ J ∩ H from inter_subset_inter_left (filter_subset _ _))
      have hRaw := bareDegree_sum_eq_effective_add_excess hJ
      change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
      have hE := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,huJ⟩)
      have hCross := bareContacts_partition (G := G) (I := J) (H := H) u
      omega
    · exact rank_twelve_no_p_seven_cone_no_local_ten ctx hH hAlpha hP h7 huH hu8 hJ hLocal h (by omega) (by omega)
    · exact rank_twelve_no_p_seven_cone_no_local_eleven ctx hH hAlpha hP h7 huH hu8 hJ hLocal h (by omega) (by omega)
  have hm : m = 3 := by omega
  subst m
  obtain ⟨hJ7,hJRet⟩ := rank_twelve_no_p_seven_cone_maximum_width ctx hH hAlpha hP h7 huH hu8 hJ hJ12
    (by omega)
  have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain (by rw [hJ7,hK1])).1
  exact ⟨J,hJ,hJ12,hChain,hKeep (mem_inter.mpr ⟨mem_insert_self _ _,hv⟩),hJ7,hJRet⟩

#print axioms rank_twelve_no_p_seven_cone_terminal
end Erdos151.Order67
