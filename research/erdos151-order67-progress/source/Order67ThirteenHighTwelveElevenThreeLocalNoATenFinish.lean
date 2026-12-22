import Order67ThirteenHighTwelveElevenThreeRetainFourDeficit

/-! Excluding grade-ten old spokes in the no-(9,7) unique-hub branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one omitted_of_positive_low_contacts)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_no_a_no_old_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ x ∈ H, x ≠ u → bareDegree G x ≤ 10)
    (hNoA : ∀ x ∈ bareRow G u ∩ H, ¬ (bareDegree G x = 9 ∧ spokes G H x = 7))
    (hs : s ∈ bareRow G u ∩ H) (hs10 : bareDegree G s = 10) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let C := bareRow G s
  let T := C ∩ H
  have hTen := rank_twelve_eleven_three_local_row_no_nine_seven_ten_spoke_forces_external_independent c hH hAlpha hSpokes
    huH hu11 hu3 hNoA hs hs10
  have hs5 := hTen.1
  have hC : G.IsIndepSet C := bare_row_independent s
  have hC10 : C.card = 10 := (bare_row_card s).trans hs10
  have hsC : s ∉ C := fun h => (mem_filter.mp h).2.1.ne rfl
  have hus := (mem_filter.mp (mem_inter.mp hs).1).2
  have hsu : Bare G s u := ⟨hus.1.symm, fun ⟨a, hsa, hua⟩ => hus.2 ⟨a, hua, hsa⟩⟩
  have huC : u ∈ C := mem_filter.mpr ⟨mem_univ _, hsu⟩
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hS8 : S.card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change S.card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS8, hH] at hc
    omega
  have hW4 : W.card = 4 := by
    change ((H \ B).erase u).card = 4
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hT5 : T.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) s).1
    change T.card + spokes G H s = bareDegree G s at hc
    omega
  have hWU : u ∉ W := fun hh => (ne_of_mem_erase hh) rfl
  have hSub : insert u W ⊆ T := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | hx
    · exact mem_inter.mpr ⟨huC, huH⟩
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hTen.2.2 x hx⟩,
        (mem_sdiff.mp (mem_of_mem_erase hx)).1⟩
  have hTEq : T = insert u W := by
    apply (eq_of_subset_of_card_le hSub ?_).symm
    rw [card_insert_of_notMem hWU, hW4, hT5]
  have hWGrade : ∀ x ∈ W, bareDegree G x ≤ 8 := by
    intro x hx
    exact rank_twelve_eleven_three_local_no_a_ten_spoke_external_grade_le_eight c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hNoA hs hs10 hx
  have hNotLocal : ¬ OrdinaryLocal G C := by
    intro hLocal
    have hFloor : 63 ≤ effective G C := effective_floor_at_local_ten c.fourFree c.no14 hC hLocal hC10
    have hHighW := sum_le_sum hWGrade
    rw [sum_const, smul_eq_mul, hW4] at hHighW
    have hHigh : (∑ x ∈ T, bareDegree G x) ≤ 43 := by
      rw [hTEq, sum_insert hWU]
      omega
    have hLow := sum_le_sum (s := C \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hCards := card_sdiff_add_card_inter C H
    change (C \ H).card + T.card = C.card at hCards
    have hPart := sum_sdiff (f := fun x => bareDegree G x) (show C ∩ H ⊆ C from inter_subset_left)
    rw [sdiff_inter_self_left] at hPart
    change (∑ x ∈ C \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
    have hAll : bareContacts G C s = 10 := by
      change (C.filter (Bare G s)).card = 10
      have he : C.filter (Bare G s) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
      rw [he, hC10]
    have hEx := single_le_sum (s := univ \ C) (f := fun x => bareContacts G C x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsC⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hC
    change (∑ x ∈ C, bareDegree G x) = effective G C + _ at hRaw
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hC hNotLocal
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hRetOld : bareContacts G (C \ H) s = 5 := by
    have he : bareContacts G (C \ H) s = spokes G H s := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C s = 10 := by
    change (C.filter (Bare G s)).card = 10
    have he : C.filter (Bare G s) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) s hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) s hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 4 ≤ bareContacts G (I \ H) s := by omega
  have hTotal : 9 ≤ bareContacts G I s := by omega
  have hsH := (mem_inter.mp hs).2
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hsH hI hI11 hRet
  have huI : u ∉ I := by
    intro huI
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huI, huH⟩)
    omega
  have hLostU : u ∈ C \ I := mem_sdiff.mpr ⟨huC, huI⟩
  have hKeepW : W ⊆ I := by
    intro x hx
    by_contra hn
    have hxC : x ∈ C := mem_filter.mpr ⟨mem_univ _, hTen.2.2 x hx⟩
    have hxLost : x ∈ C \ I := mem_sdiff.mpr ⟨hxC, hn⟩
    have he := (card_le_one.mp hStep.lost) x hxLost u hLostU
    exact (ne_of_mem_erase hx) he
  have hChain : EnlargementChain C I 1 := .step hStep.size hStep.lost (.refl I)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have huLostHigh : u ∈ (C ∩ H) \ I := mem_sdiff.mpr ⟨mem_inter.mpr ⟨huC, huH⟩, huI⟩
  have hLostPos := card_pos.mpr ⟨u, huLostHigh⟩
  change (C ∩ H).card = 5 at hT5
  have hWidth6 : (I ∩ H).card ≤ 6 := by omega
  let V := I ∩ H
  have hEach : ∀ x ∈ V, bareDegree G x + (if x ∈ W then 1 else 0) ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    by_cases hxW : x ∈ W
    · have hh := hWGrade x hxW
      simp only [hxW, ite_true]
      omega
    · have hx10 : bareDegree G x ≠ 10 := by
        intro hx10
        have hxB : x ∈ B := by
          by_contra hn
          exact hxW (mem_erase.mpr ⟨hxu, mem_sdiff.mpr ⟨hxH, hn⟩⟩)
        have hxS : x ∈ S := mem_inter.mpr ⟨hxB, hxH⟩
        have hxTen := rank_twelve_eleven_three_local_row_no_nine_seven_ten_spoke_forces_external_independent c hH hAlpha hSpokes
          huH hu11 hu3 hNoA hxS hx10
        obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < W.card)
        have hwI := hKeepW hw
        have hxw := hxTen.2.2 w hw
        exact hI hxI hwI hxw.1.ne hxw.1
      have hxCap := hUnique x hxH hxu
      simp only [hxW, ite_false, add_zero]
      omega
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hWIn : W ⊆ V.filter (· ∈ W) := by
    intro x hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hKeepW hx, hxH⟩, hx⟩
  have hWBound := card_le_card hWIn
  rw [hW4] at hWBound
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + V.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ V, bareDegree G x) = _ at hPart
  have hsI := omitted_of_positive_low_contacts (H := H) hI (by omega : 0 < bareContacts G (I \ H) s)
  have hLocal := retained_contacts_local_of_successor_cap hsH hI (k := 2) (by omega)
    (fun K hK hKsize hsK => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hK (by omega) hsK)
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hsI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change V.card ≤ 6 at hWidth6
  omega

#print axioms rank_twelve_eleven_three_unique_hub_no_a_no_old_ten
end Erdos151.Order67
