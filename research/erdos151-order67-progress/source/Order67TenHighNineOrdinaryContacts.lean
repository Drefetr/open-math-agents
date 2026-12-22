import Order67TenHighNineWidthThree

/-! Ordinary contact and bare deficit bounds on a centered maximum nine. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph AtMostFiveHigh
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem bare_contacts_le_ordinary_contacts (I : Finset (Fin 67)) (u : Fin 67) :
    bareContacts G I u ≤ ordinaryContacts G I u := by
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩

open Classical in
private theorem ordinary_selected_contact_partition (I : Finset (Fin 67)) (u : Fin 67) :
    ordinaryContacts G (I \ H) u + ordinaryContacts G (I ∩ H) u = ordinaryContacts G I u := by
  let A := I.filter (G.Adj u)
  have hLeft : A.filter (fun v => v ∉ H) = (I \ H).filter (G.Adj u) := by
    ext v
    simp only [A, mem_filter, mem_sdiff]
    tauto
  have hRight : A.filter (fun v => v ∈ H) = (I ∩ H).filter (G.Adj u) := by
    ext v
    simp only [A, mem_filter, mem_inter]
    tauto
  have h := card_filter_add_card_filter_not (s := A) (fun v => v ∈ H)
  rw [hLeft, hRight] at h
  exact (Nat.add_comm _ _).trans h

open Classical in
/-- At a nine-set the high anchors must carry enough ordinary low contacts
after the omitted center pays for its retained lows. -/
theorem Context.nine_high_ordinary_low_contact_lower (c : Context G H)
    (hAlpha : G.indepNum = 9) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∈ H \ I)
    (hTwo : 2 ≤ ordinaryContacts G I u) :
    15 * (I ∩ H).card + ordinaryContacts G (I \ H) u ≤
      39 + ∑ v ∈ I ∩ H, ordinaryContacts G (lows H) v := by
  let S := I ∩ H
  let Y := H \ I
  let T := Y.erase u
  let O := ∑ v ∈ univ \ I, (ordinaryContacts G I v - 2)
  let W := ∑ v ∈ T, (ordinaryContacts G I v - 2)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hLedger := ordinary_private_card_add_degree_sum hI hLocal.1
  have hPrivate := ordinary_private_budget_of_local (P := ∅) c.fourFree hLocal (empty_subset I) (by simp)
  change (∑ v ∈ I, G.degree v) + ((univ \ I).filter (fun v => ordinaryContacts G I v = 1)).card =
    2 * (67 - I.card) + O at hLedger
  change ((univ \ I).filter (fun v => ordinaryContacts G I v = 1)).card + 0 ≤ 2 * I.card at hPrivate
  have hLower : 98 + O ≤ ∑ v ∈ I, G.degree v := by omega
  have hOrdinaryHigh (v : Fin 67) (hv : v ∈ S) : ordinaryContacts G H v = ordinaryContacts G Y v := by
    change (H.filter (G.Adj v)).card = ((H \ I).filter (G.Adj v)).card
    congr 1
    ext w
    simp only [mem_filter, mem_sdiff]
    exact ⟨fun ⟨hwH, hvw⟩ => ⟨⟨hwH, fun hwI => hI (mem_inter.mp hv).1 hwI hvw.ne hvw⟩, hvw⟩,
      fun h => ⟨h.1.1, h.2⟩⟩
  have hHighDegree : (∑ v ∈ S, G.degree v) =
      (∑ v ∈ S, ordinaryContacts G (lows H) v) + ∑ v ∈ Y, ordinaryContacts G S v := by
    rw [← sum_ordinary_contacts_comm S Y, ← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rw [← hOrdinaryHigh v hv]
    exact (ordinary_degree_high_low_partition G H v).symm
  have hOther (v : Fin 67) (_ : v ∈ T) :
      ordinaryContacts G S v ≤ 2 + (ordinaryContacts G I v - 2) := by
    have hCard : ordinaryContacts G S v ≤ ordinaryContacts G I v :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    omega
  have hOtherSum : (∑ v ∈ T, ordinaryContacts G S v) ≤ 2 * T.card + W := by
    have h := sum_le_sum (s := T) hOther
    simpa [sum_add_distrib, Nat.mul_comm] using h
  have hOut : insert u T ⊆ univ \ I := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hu).2⟩
    · exact mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_of_mem_erase hv)).2⟩
  have hCenterCharge := sum_le_sum_of_subset_of_nonneg hOut
    (f := fun v => ordinaryContacts G I v - 2) (fun _ _ _ => Nat.zero_le _)
  have huT : u ∉ T := notMem_erase _ _
  rw [sum_insert huT] at hCenterCharge
  change (ordinaryContacts G I u - 2) + W ≤ O at hCenterCharge
  have hContact := ordinary_selected_contact_partition (G := G) (H := H) I u
  change ordinaryContacts G (I \ H) u + ordinaryContacts G S u = ordinaryContacts G I u at hContact
  have hHighSplit := sum_erase_add Y (ordinaryContacts G S) hu
  change (∑ v ∈ T, ordinaryContacts G S v) + ordinaryContacts G S u =
    ∑ v ∈ Y, ordinaryContacts G S v at hHighSplit
  have hLowDeg : (∑ v ∈ I \ H, G.degree v) ≤ 13 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v _ => c.degree v)
  have hDegree := sum_sdiff (f := fun v => G.degree v) (show S ⊆ I from inter_subset_left)
  change (∑ v ∈ I \ (I ∩ H), G.degree v) + (∑ v ∈ S, G.degree v) = _ at hDegree
  rw [sdiff_inter_self_left] at hDegree
  have hPart := card_sdiff_add_card_inter I H
  have hHighPart := c.high_partition I
  change (I \ H).card + S.card = I.card at hPart
  change Y.card + S.card = 10 at hHighPart
  have hTCard : T.card = Y.card - 1 := card_erase_of_mem hu
  change 15 * S.card + ordinaryContacts G (I \ H) u ≤ 39 + ∑ v ∈ S, ordinaryContacts G (lows H) v
  omega

open Classical in
theorem Context.nine_centered_grade_deficit_bound (c : Context G H)
    (hAlpha : G.indepNum = 9) {I : Finset (Fin 67)} {u : Fin 67} {r : Nat}
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hu : u ∉ I) (hContact : r ≤ bareContacts G I u) :
    52 + (r - 2) + (∑ v ∈ I ∩ H, (8 - bareDegree G v)) ≤ 45 + 3 * (I ∩ H).card := by
  have hFloor := c.nine_floor hAlpha I hI hI9
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hCharge := single_le_sum (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, hu⟩)
  have hLow : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using sum_le_sum (s := I \ H) (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
  have hHigh : (∑ v ∈ I ∩ H, bareDegree G v) + (∑ v ∈ I ∩ H, (8 - bareDegree G v)) =
      8 * (I ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _v ∈ I ∩ H, (8 : Nat) := sum_congr rfl (fun v _ =>
        Nat.add_sub_of_le (c.nine_bare_grade_le_eight hAlpha v))
      _ = _ := by simp [Nat.mul_comm]
  have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hCut
  have hPart := card_sdiff_add_card_inter I H
  omega

end
end Erdos151.Order67.TenHighThirteen
