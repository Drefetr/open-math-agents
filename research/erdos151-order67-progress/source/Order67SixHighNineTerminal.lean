import Order67BarePacking
import Order67OrdinaryTerminalBudget
import Order67SixHighCover
import Order67TenAnchorCross

/-! The last independence-nine rank with six high vertices. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- A bare eight must enlarge, and its retained contacts overrun the
effective nine-floor when there are six highs with at most six low spokes. -/
theorem six_highs_bare_degree_le_seven_of_low_spokes {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hG : G.CliqueFree 4) (hH : H.card = 6)
    (hDegree : ∀ v, G.degree v ≤ 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2) (u : Fin 67) :
    bareDegree G u ≤ 7 := by
  by_contra! hLarge
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  let A := univ.filter (Bare G u)
  have hA8 : 8 ≤ A.card := hLarge
  obtain ⟨B, hBA, hB8⟩ := exists_subset_card_eq hA8
  have hB : G.IsIndepSet B := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hBA)
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp (hBA hu)).2.1
  have hBContacts : bareContacts G B u = 8 := by
    change (B.filter (Bare G u)).card = 8
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp (hBA hx)).2), hB8]
  have hNonlocal : ¬ OrdinaryLocal G B := by
    intro hLocal
    have hCharge := single_le_sum (s := univ \ B) (f := fun v => bareContacts G B v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
    have hBudget := ordinary_local_deficit_private_excess_bound hG hB hLocal (empty_subset _)
      (by simp) (fun v _ => hDegree v)
    simp only [card_empty, add_zero] at hBudget
    rw [hBContacts] at hCharge
    omega
  obtain ⟨I, hI, hI9, hLost⟩ := exists_ordinary_enlargement hB hNonlocal
  have hSize : I.card = 9 := by omega
  have hRetained : B ∩ I ⊆ I.filter (Bare G u) := by
    intro x hx
    obtain ⟨hxB, hxI⟩ := mem_inter.mp hx
    exact mem_filter.mpr ⟨hxI, (mem_filter.mp (hBA hxB)).2⟩
  have hKeep : 7 ≤ bareContacts G I u := by
    have hCount := card_sdiff_add_card_inter B I
    have hSubset := card_le_card hRetained
    change 7 ≤ (I.filter (Bare G u)).card
    omega
  have huI : u ∉ I := by
    intro hu
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < bareContacts G I u by omega)
    obtain ⟨hvI, huv⟩ := mem_filter.mp hv
    exact hI hu hvI huv.1.ne huv.1
  have hSelectedHigh : bareContacts G (I ∩ H) u ≤ (I ∩ H).card := card_filter_le _ _
  have hPartition := bareContacts_partition (I := I) (H := H) (G := G) u
  have hCharge := single_le_sum (s := H \ I) (f := bareContacts G (I \ H))
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨huH, huI⟩)
  have hCap := effective_sum_add_low_contacts_to_highs_le (H := H) hI
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hSum : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) ≤ 6 * (I ∩ H).card := by
    simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hSpokes x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHighPart : (H \ I).card + (I ∩ H).card = 6 := by
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hMinimum := hFloor I hI hSize
  omega

open Classical in
/-- At six highs and independence nine, the low and high degree caps,
the effective nine-floor, and individual high avoidance are incompatible. -/
theorem six_highs_false_of_avoidable_nines {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 6) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSpokes : ∀ v ∈ H, bareContacts G (univ \ H) v ≤ 6)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    (hAvoid : ∀ v ∈ H, ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ v ∉ I) :
    False := by
  let cut (I : Finset (Fin 67)) (y : Fin 67) := min (bareContacts G (I ∩ H) y) 2
  have hHighCount (I : Finset (Fin 67)) : (H \ I).card + (I ∩ H).card = 6 := by
    rw [inter_comm I H, card_sdiff_add_card_inter, hH]
  have hRank (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      4 ≤ (I ∩ H).card ∧ (I ∩ H).card ≤ 5 := by
    have hFloorI := hFloor I hI hI9
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hPart := card_sdiff_add_card_inter I H
    have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
    have hHighSum : (∑ x ∈ I ∩ H, bareDegree G x) ≤ 7 * (I ∩ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hGrade x (mem_inter.mp hx).2)
    have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    have hDiff : I \ (I ∩ H) = I \ H := by
      ext v
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hDiff] at hSplit
    have hCap := effective_sum_le_capped_high_contacts (H := H) hI
    have hSpokeSum : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) ≤ 6 * (I ∩ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hSpokes x (mem_inter.mp hx).2)
    have hHighPart := hHighCount I
    refine ⟨by omega, ?_⟩
    by_contra! hLarge
    have hEmpty : H \ I = ∅ := card_eq_zero.mp (by omega)
    rw [hEmpty, sum_empty] at hCap
    omega
  have hCap (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ 45 + (I ∩ H).card + ∑ y ∈ H \ I, cut I y := by
    have hCapI := effective_sum_le_capped_high_contacts (H := H) hI
    have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I \ H) fun x hx => hLow x (mem_sdiff.mp hx).2)
    have hSpokeSum : (∑ x ∈ I ∩ H, bareContacts G (univ \ H) x) ≤ 6 * (I ∩ H).card := by
      simpa [Nat.mul_comm] using (sum_le_sum (s := I ∩ H) fun x hx => hSpokes x (mem_inter.mp hx).2)
    have hPart := card_sdiff_add_card_inter I H
    have hFloorI := hFloor I hI hI9
    change _ ≤ _ + _ + ∑ y ∈ H \ I, cut I y at hCapI
    omega
  have hAllFour (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      (I ∩ H).card = 4 := by
    obtain ⟨hFour, hFive⟩ := hRank I hI hI9
    by_contra hNotFour
    have hRankFive : (I ∩ H).card = 5 := by omega
    obtain ⟨u, hu⟩ := card_eq_one.mp (show (H \ I).card = 1 by have := hHighCount I; omega)
    have huOut : u ∈ H \ I := hu.symm ▸ mem_singleton_self u
    have huH := (mem_sdiff.mp huOut).1
    have hInI {x : Fin 67} (hx : x ∈ H) (hxNe : x ≠ u) : x ∈ I := by
      by_contra hxI
      exact hxNe (mem_singleton.mp (hu ▸ mem_sdiff.mpr ⟨hx, hxI⟩))
    have hCapI := hCap I hI hI9
    rw [hu, sum_singleton, hRankFive] at hCapI
    let A := (I ∩ H).filter (Bare G u)
    have hA : 2 ≤ A.card := by
      change 52 ≤ 50 + min A.card 2 at hCapI
      omega
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < A.card by omega)
    obtain ⟨hvIH, huv⟩ := mem_filter.mp hv
    have hvH := (mem_inter.mp hvIH).2
    obtain ⟨J, hJ, hJ9, hvJ⟩ := hAvoid v hvH
    have hCapJ := hCap J hJ hJ9
    have hJCount := hHighCount J
    obtain ⟨hJFour, _⟩ := hRank J hJ hJ9
    by_cases huJ : u ∈ J
    · have hAO : A ⊆ H \ J := by
        intro x hx
        obtain ⟨hxIH, hux⟩ := mem_filter.mp hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp hxIH).2, fun hxJ => hJ huJ hxJ hux.1.ne hux.1⟩
      have hSize := card_le_card hAO
      have hSum : (∑ y ∈ H \ J, cut J y) ≤ (H \ J).card := by
        simpa using (sum_le_sum (s := H \ J) fun y hy => show cut J y ≤ 1 by
          have hyI : y ∈ I := hInI (mem_sdiff.mp hy).1 (by
            intro heq
            exact (mem_sdiff.mp hy).2 (heq.symm ▸ huJ))
          have hFilter : (J ∩ H).filter (Bare G y) ⊆ {u} := by
            intro x hx
            obtain ⟨hxJH, hyx⟩ := mem_filter.mp hx
            apply mem_singleton.mpr
            by_contra hxNe
            exact hI hyI (hInI (mem_inter.mp hxJH).2 hxNe) hyx.1.ne hyx.1
          show min ((J ∩ H).filter (Bare G y)).card 2 ≤ 1
          have hCard := card_le_card hFilter
          simpa using (min_le_left ((J ∩ H).filter (Bare G y)).card 2).trans hCard)
      omega
    · have hPair : ({u, v} : Finset (Fin 67)) ⊆ H \ J := by
        intro y hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_sdiff.mpr ⟨huH, huJ⟩
        · obtain rfl := mem_singleton.mp hy
          exact mem_sdiff.mpr ⟨hvH, hvJ⟩
      have hPairSize : ({u, v} : Finset (Fin 67)).card = 2 := card_pair huv.1.ne
      have hEq := eq_of_subset_of_card_le hPair (by omega)
      have hZero : cut J v = 0 := by
        have hEmpty : (J ∩ H).filter (Bare G v) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨hxJH, hvx⟩ := mem_filter.mp hx
          have hxNe : x ≠ u := fun heq => huJ (heq ▸ (mem_inter.mp hxJH).1)
          exact hI (mem_inter.mp hvIH).1 (hInI (mem_inter.mp hxJH).2 hxNe) hvx.1.ne hvx.1
        change min ((J ∩ H).filter (Bare G v)).card 2 = 0
        simp [hEmpty]
      rw [← hEq, sum_insert (notMem_singleton.mpr huv.1.ne), sum_singleton, hZero, add_zero] at hCapJ
      have hTwo : cut J u ≤ 2 := min_le_right _ _
      have hOmit := card_le_card hPair
      omega
  have hMeet (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      ∀ y ∈ H \ I, ∃ x ∈ I ∩ H, G.Adj y x := by
    intro y hy
    by_contra! hMiss
    have hZero : cut I y = 0 := by
      have hEmpty : (I ∩ H).filter (Bare G y) = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun x hx => hMiss x (mem_filter.mp hx).1 (mem_filter.mp hx).2.1
      change min ((I ∩ H).filter (Bare G y)).card 2 = 0
      simp [hEmpty]
    have hICap := hCap I hI hI9
    have hIFour := hAllFour I hI hI9
    have hICount := hHighCount I
    have hErase : ((H \ I).erase y).card = 1 := by rw [card_erase_of_mem hy]; omega
    have hRest : (∑ z ∈ (H \ I).erase y, cut I z) ≤ 2 := by
      calc
        _ ≤ ∑ _ ∈ (H \ I).erase y, (2 : ℕ) := sum_le_sum fun _ _ => min_le_right _ _
        _ = 2 := by simp [hErase]
    have hSum := sum_erase_add _ (cut I) hy
    omega
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < H.card by omega)
  obtain ⟨I, hI, hI9, _⟩ := hAvoid u hu
  have hNoIso (v : Fin 67) (hv : v ∈ H) : ∃ x ∈ H, G.Adj v x := by
    obtain ⟨J, hJ, hJ9, hvJ⟩ := hAvoid v hv
    obtain ⟨x, hx, hvx⟩ := hMeet J hJ hJ9 v (mem_sdiff.mpr ⟨hv, hvJ⟩)
    exact ⟨x, (mem_inter.mp hx).2, hvx⟩
  apply false_of_avoidable_independent_fours hH (hAllFour I hI hI9) inter_subset_right
    (hI.mono (by exact_mod_cast inter_subset_left)) hNoIso
  · intro y hy
    have hyI : y ∉ I := fun h => (mem_sdiff.mp hy).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hy).1⟩)
    exact hMeet I hI hI9 y (mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, hyI⟩)
  · intro y hy
    obtain ⟨J, hJ, hJ9, hyJ⟩ := hAvoid y hy
    exact ⟨J ∩ H, inter_subset_right, hAllFour J hJ hJ9,
      hJ.mono (by exact_mod_cast inter_subset_left), fun h => hyJ (mem_inter.mp h).1⟩

#print axioms six_highs_bare_degree_le_seven_of_low_spokes
#print axioms six_highs_false_of_avoidable_nines

end Erdos151.Order67
