import Order67ElevenHighThirteenInitial
import Order67TenHighTwelveInitial

/-! The rank-thirteen terminal using the small group of non-eight-spoke highs. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem Context.thirteen_impossible_of_eight_spoke_count_and_isolation
    (c : Context G H) (hAlpha : G.indepNum = 13)
    (hSpoke : ∀ v ∈ H, spokes G H v ≤ 8)
    (hNoBareHigh : ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, Bare G v w → False)
    (hCount : 8 ≤ (H.filter (fun v => spokes G H v = 8)).card) : False := by
  let E := H.filter fun v => spokes G H v ≠ 8
  have hE3 : E.card ≤ 3 := by
    have hPart := card_filter_add_card_filter_not (s := H) (fun v => spokes G H v = 8)
    change (H.filter (fun v => spokes G H v = 8)).card + E.card = H.card at hPart
    have := c.eleven
    omega
  have hPartition (v : Fin 67) :
      bareDegree G v = spokes G H v + bareContacts G H v :=
    TenHighThirteen.bare_grade_spoke_partition (G := G) (H := H) v
  have hEightGrade (v : Fin 67) (hv : v ∈ H) (hv8 : spokes G H v = 8) : bareDegree G v = 8 := by
    have hNone : H.filter (Bare G v) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hNoBareHigh v hv hv8 w (mem_filter.mp hw).1 (mem_filter.mp hw).2
    have hZero : bareContacts G H v = 0 := by
      change (H.filter (Bare G v)).card = 0
      rw [hNone, card_empty]
    have := hPartition v
    omega
  have hNeighbors (v : Fin 67) (hv : v ∈ H) : H.filter (Bare G v) ⊆ E.erase v := by
    intro w hw
    obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
    refine mem_erase.mpr ⟨hvw.1.ne.symm, mem_filter.mpr ⟨hwH, ?_⟩⟩
    intro hw8
    exact hNoBareHigh w hwH hw8 v hv
      ⟨hvw.1.symm, fun ⟨z, hzw, hzv⟩ => hvw.2 ⟨z, hzv, hzw⟩⟩
  have hNineCap (v : Fin 67) (hv : v ∈ H) : bareDegree G v ≤ 9 := by
    by_cases hv8 : spokes G H v = 8
    · have := hEightGrade v hv hv8
      omega
    have hvE : v ∈ E := mem_filter.mpr ⟨hv, hv8⟩
    have hSize := card_le_card (hNeighbors v hv)
    rw [card_erase_of_mem hvE] at hSize
    change bareContacts G H v ≤ E.card - 1 at hSize
    have := hSpoke v hv
    have := hPartition v
    omega
  have hOne (I : Finset (Fin 67)) (hI : G.IsIndepSet I) {v w : Fin 67}
      (hv : v ∈ I ∩ H) (hw : w ∈ I ∩ H)
      (hv9 : bareDegree G v = 9) (hw9 : bareDegree G w = 9) : v = w := by
    by_contra hNe
    have hvH := (mem_inter.mp hv).2
    have hwH := (mem_inter.mp hw).2
    have hvE : v ∈ E := mem_filter.mpr ⟨hvH, fun h => by
      have := hEightGrade v hvH h
      omega⟩
    have hwE : w ∈ E := mem_filter.mpr ⟨hwH, fun h => by
      have := hEightGrade w hwH h
      omega⟩
    have hSub : H.filter (Bare G v) ⊆ (E.erase v).erase w := by
      intro z hz
      refine mem_erase.mpr ⟨?_, hNeighbors v hvH hz⟩
      intro hEq
      subst z
      exact hI (mem_inter.mp hv).1 (mem_inter.mp hw).1 hNe (mem_filter.mp hz).2.1
    have hSize := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨fun hEq => hNe hEq.symm, hwE⟩),
      card_erase_of_mem hvE] at hSize
    change bareContacts G H v ≤ E.card - 1 - 1 at hSize
    have hV := hSpoke v hvH
    have hV8 := (mem_filter.mp hvE).2
    have hP := hPartition v
    omega
  have hRawCap (I : Finset (Fin 67)) (hI : G.IsIndepSet I) :
      (∑ v ∈ I, bareDegree G v) ≤ 5 * (I \ H).card + 8 * (I ∩ H).card + 1 := by
    let S := I ∩ H
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ v ∈ I \ (I ∩ H), bareDegree G v) + (∑ v ∈ S, bareDegree G v) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    have hLow := c.low_raw_cap (J := I \ H)
      (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
    by_cases hExists : ∃ v ∈ S, bareDegree G v = 9
    · obtain ⟨v, hv, hv9⟩ := hExists
      have hRest := sum_le_sum (s := S.erase v) (f := bareDegree G) (g := fun _ => 8)
        fun w hw => by
          have hwS := mem_of_mem_erase hw
          have hCap := hNineCap w (mem_inter.mp hwS).2
          by_contra! hBig
          exact (ne_of_mem_erase hw) (hOne I hI hwS hv (by omega) hv9)
      rw [sum_const, smul_eq_mul, card_erase_of_mem hv] at hRest
      have hErase := sum_erase_add S (bareDegree G) hv
      have hPos := card_pos.mpr ⟨v, hv⟩
      change _ ≤ 5 * (I \ H).card + 8 * S.card + 1
      omega
    · push Not at hExists
      have hRest := sum_le_sum (s := S) (f := bareDegree G) (g := fun _ => 8)
        fun v hv => by
          have := hNineCap v (mem_inter.mp hv).2
          have := hExists v hv
          omega
      rw [sum_const, smul_eq_mul] at hRest
      change _ ≤ 5 * (I \ H).card + 8 * S.card + 1
      omega
  obtain ⟨u, huA⟩ := card_pos.mp (show 0 < (H.filter (fun v => spokes G H v = 8)).card by omega)
  obtain ⟨hu, hu8⟩ := mem_filter.mp huA
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hC : G.IsIndepSet C := bareNeighbors_independent G (lows H) u
  have hCL : C ⊆ lows H := filter_subset _ _
  have hOld (v : Fin 67) (hv : v ∈ C) : Bare G u v := (mem_filter.mp hv).2
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hC
  have hBounds := enlargement_chain_bounds hChain
  have hMax := hI.card_le_indepNum
  have hSize : I.card = 8 + m := by omega
  have hWidth := low_chain_high_bound hCL hChain
  obtain ⟨huI, hKeep⟩ := retained_center_contact hOld hI hChain (by omega)
  rw [hC8] at hKeep
  have hCharge := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCap := hRawCap I hI
  have hOrd := ordinary_local_deficit_private_excess_bound (P := ∅) c.fourFree
    hI hLocal (empty_subset _) (by simp) (fun v _ => c.degree v)
  have hMpos : 0 < m := by omega
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    omega
  · simp [hSize, rankFloor] at hFloor
    have hRetain := c.retained_spoke_budget hu hCL hOld hI hChain (by omega)
      (s := 8) (fun v hv => hSpoke v (mem_inter.mp hv).2)
    have hHigh := c.high_partition I
    have hOut := card_pos.mpr ⟨u, mem_sdiff.mpr ⟨hu, huI⟩⟩
    omega

#print axioms Context.thirteen_impossible_of_eight_spoke_count_and_isolation

end

end Erdos151.Order67.ElevenHighThirteen
