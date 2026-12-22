import Order67AtMostFiveHighCommon

/-! Five high vertices cannot occur at ordinary independence ten. -/
namespace Erdos151.Order67.AtMostFiveHigh

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.high_meets_retained_eight (c : Context G H) (hAlpha : G.indepNum = 10)
    {C J : Finset (Fin 67)} {u v : Fin 67} (hv : v ∈ H)
    (hSpokes : ∀ w ∈ C, Bare G u w)
    (hJ : G.IsIndepSet J) (hJL : J ⊆ lows H) (hJ8 : J.card = 8)
    (hKept : 7 ≤ (C ∩ J).card) : 0 < ordinaryContacts G J v := by
  by_contra! hZero
  have hMiss (x : Fin 67) (hx : x ∈ J) : ¬ G.Adj v x := by
    intro hadj
    have hPos : 0 < ordinaryContacts G J v := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, hadj⟩⟩
    omega
  have hvOut : v ∉ J := fun h => (mem_sdiff.mp (hJL h)).2 hv
  let A := insert v J
  have hA : G.IsIndepSet A := indep_insert_of_misses hJ hMiss
  have hA9 : A.card = 9 := by rw [show A = insert v J by rfl, card_insert_of_notMem hvOut, hJ8]
  have hAHigh : A ∩ H = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxA with rfl | hxJ
      · exact mem_singleton_self _
      · exact ((mem_sdiff.mp (hJL hxJ)).2 hxH).elim
    · rintro hx
      obtain rfl := mem_singleton.mp hx
      exact mem_inter.mpr ⟨mem_insert_self _ _, hv⟩
  have hWidth : (A ∩ H).card = 1 := by rw [hAHigh, card_singleton]
  have hRawA := bareDegree_sum_eq_effective_add_excess hA
  have hRankA := c.raw_rank_cap (I := A)
  have hPartA := card_sdiff_add_card_inter A H
  have hNot : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine c.fourFree c.no14 hA hLocal hA9
    rw [hAlpha] at hRankA
    omega
  obtain ⟨K, hK, hStep⟩ := exists_ordinary_enlargement_step hA hNot
  have hK10 : K.card = 10 := hStep.size.trans (by rw [hA9])
  have hRankLow := ten_independent_high_count_ge_three c.fourFree c.no14 hAlpha c.lowGrade hK hK10
  have hGrow := step_high_bound (H := H) hStep
  have hKHigh : (K ∩ H).card = 3 := by omega
  have hLost : ((C ∩ J) \ K).card ≤ 1 := by
    have hSub : (C ∩ J) \ K ⊆ A \ K := fun x hx =>
      mem_sdiff.mpr ⟨mem_insert_of_mem (mem_inter.mp (mem_sdiff.mp hx).1).2, (mem_sdiff.mp hx).2⟩
    exact (card_le_card hSub).trans hStep.lost
  have hCard := card_sdiff_add_card_inter (C ∩ J) K
  have hRetain : 6 ≤ (C ∩ J ∩ K).card := by omega
  have hSub : C ∩ J ∩ K ⊆ K.filter (Bare G u) := fun x hx =>
    mem_filter.mpr ⟨(mem_inter.mp hx).2, hSpokes x (mem_inter.mp (mem_inter.mp hx).1).1⟩
  have hContact : 6 ≤ bareContacts G K u := hRetain.trans (card_le_card hSub)
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (C ∩ J ∩ K).card by omega)
  obtain ⟨hxK, hBare⟩ := mem_filter.mp (hSub hx)
  have huOut : u ∉ K := fun hu => hK hu hxK hBare.1.ne hBare.1
  have hCharge := single_le_sum (f := fun v => bareContacts G K v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huOut⟩)
  have hLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hK hLocal hK10
  have hRaw := bareDegree_sum_eq_effective_add_excess hK
  have hRank := c.raw_rank_cap (I := K)
  have hPart := card_sdiff_add_card_inter K H
  rw [hAlpha] at hRank
  omega

open Classical in
private theorem Context.seven_spokes_at_ten (c : Context G H) (hAlpha : G.indepNum = 10) :
    ∀ u ∈ H, spokes G H u ≤ 7 := by
  intro u hu
  by_contra! hLarge
  let C := (lows H).filter (Bare G u)
  have hCL : C ⊆ lows H := filter_subset _ _
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hMax (J : Finset (Fin 67)) (hJL : J ⊆ lows H) (hJ : G.IsIndepSet J) : J.card ≤ 8 :=
    ten_independence_low_set_card_le_eight c.fourFree c.no14 hAlpha c.lowGrade hJ hJL
  have hC8 : C.card = 8 := by
    have h := hMax C hCL hC
    change 7 < C.card at hLarge
    omega
  have hSpokes (w : Fin 67) (hw : w ∈ C) : Bare G u w := (mem_filter.mp hw).2
  have hAll (w : Fin 67) (hw : w ∈ H) : 0 < ordinaryContacts G C w :=
    c.high_meets_retained_eight hAlpha hw hSpokes hC hCL hC8 (by rw [inter_self, hC8]; decide)
  obtain ⟨hFib, hBudget⟩ := c.low_eight_fibers hC hCL hC8 hMax
  have hu8 : ordinaryContacts G C u = 8 := by
    change (C.filter (G.Adj u)).card = 8
    rw [filter_eq_self.mpr (fun v hv => (hSpokes v hv).1), hC8]
  have hSplit := sum_erase_add H (ordinaryContacts G C) hu
  rw [hu8] at hSplit
  have hPeers : (H.erase u).card = 4 := by rw [card_erase_of_mem hu, c.five]
  have hPeerSum : 4 ≤ ∑ w ∈ H.erase u, ordinaryContacts G C w := by
    have h := sum_le_sum (s := H.erase u) (f := fun _ => (1 : Nat))
      fun w hw => hAll w (mem_of_mem_erase hw)
    simpa [hPeers] using h
  have hCap (a : Fin 67) (ha : a ∈ C) : (fiber G C (lows H \ C) a).card ≤ 2 :=
    fiber_card_le_two c.fourFree (hFib a ha)
  have hSum := sum_le_sum (s := C) (g := fun _ => (2 : Nat)) hCap
  rw [sum_fiber_sizes, sum_const, smul_eq_mul, hC8] at hSum
  have hPrivateExact : (oneContact G C (lows H \ C)).card = 16 := by omega
  have hPeerExact : (∑ w ∈ H.erase u, ordinaryContacts G C w) = 4 := by omega
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (H.erase u).card by omega)
  have hv1 : ordinaryContacts G C v = 1 := by
    have hEq : (∑ w ∈ H.erase u, (1 : Nat)) = ∑ w ∈ H.erase u, ordinaryContacts G C w := by
      rw [sum_const, smul_eq_mul, hPeers, hPeerExact]
    have hEach (w : Fin 67) (hw : w ∈ H.erase u) : 1 ≤ ordinaryContacts G C w :=
      hAll w (mem_of_mem_erase hw)
    exact ((sum_eq_sum_iff_of_le hEach).mp hEq v hv).symm
  obtain ⟨a, ha⟩ := card_eq_one.mp hv1
  have hvFiber : v ∈ fiber G C H a := mem_filter.mpr ⟨mem_of_mem_erase hv, ha⟩
  have haC := (fiber_contact hvFiber).1
  have hFiber2 : (fiber G C (lows H \ C) a).card = 2 := by
    have hEq : (∑ a ∈ C, (fiber G C (lows H \ C) a).card) = ∑ _a ∈ C, (2 : Nat) := by
      rw [sum_fiber_sizes, hPrivateExact, sum_const, smul_eq_mul, hC8]
    exact (sum_eq_sum_iff_of_le hCap).mp hEq a haC
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (fiber G C (lows H \ C) a).card by omega)
  have hMeet (K : Finset (Fin 67)) (hKL : K ⊆ lows H) (hK : G.IsIndepSet K)
      (hK8 : K.card = 8) (hKeep : 7 ≤ (C ∩ K).card) : 0 < ordinaryContacts G K v :=
    c.high_meets_retained_eight hAlpha (mem_of_mem_erase hv) hSpokes hK hKL hK8 hKeep
  exact four_clique_absurd c.fourFree (fiber_contact hx).2.symm (fiber_contact hy).2.symm
    (hFib a haC hx hy hne) (fiber_contact hvFiber).2
    (low_holder_seen hC hCL hC8 haC hvFiber hx hMeet)
    (low_holder_seen hC hCL hC8 haC hvFiber hy hMeet)

open Classical in
theorem Context.independence_ten_impossible (c : Context G H) (hAlpha : G.indepNum = 10) : False := by
  have hSpokes := c.seven_spokes_at_ten hAlpha
  obtain ⟨I, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hI10 := hMax.card_eq.trans hAlpha
  have hLocal := ordinary_local_of_maximum_independent hMax.isIndepSet hMax.card_eq
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hMax.isIndepSet hLocal hI10
  change 63 ≤ effective G I at hFloor
  have hCap := c.effective_rank_cap hMax.isIndepSet (fun v hv => hSpokes v (mem_inter.mp hv).2)
  have hSome := c.high_partition I
  have hPart := card_sdiff_add_card_inter I H
  omega

#print axioms Context.independence_ten_impossible

end
end Erdos151.Order67.AtMostFiveHigh
