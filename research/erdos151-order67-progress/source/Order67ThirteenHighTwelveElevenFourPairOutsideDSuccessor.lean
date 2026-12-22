import Order67ThirteenHighTwelveElevenFourPairOutsideDA

/-! A D high missing the sole eleven hub has a tight six-high local successor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent low_contacts_drop_at_most_one)

open Classical in
theorem rank_twelve_eleven_four_pair_outside_d_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hw : w ∈ (H \ bareRow G u).erase u) (hw10 : bareDegree G w = 10)
    (hw6 : spokes G H w = 6) (hwv : ¬ Bare G v w) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ OrdinaryLocal G I ∧ I.card = 11 ∧
      (I ∩ H).card = 6 ∧ u ∉ I ∧ (bareRow G w ∩ H) ⊆ I ∧
      5 ≤ bareContacts G (I \ H) w ∧ 9 ≤ bareContacts G I w ∧
      (∀ x ∈ I ∩ H, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
        (bareDegree G x = 10 ∧ spokes G H x = 6)) := by
  let C := bareRow G w
  let W := (H \ bareRow G u).erase u
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hwB := (mem_sdiff.mp (mem_of_mem_erase hw)).2
  have hC : G.IsIndepSet C := bare_row_independent w
  have hC10 : C.card = 10 := (bare_row_card w).trans hw10
  have hC4 : (C ∩ H).card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change (C ∩ H).card + spokes G H w = bareDegree G w at hc
    omega
  have hNot : ¬ OrdinaryLocal G C := by
    intro hLocal
    obtain ⟨r, hrC, hr11⟩ := rank_twelve_local_ten_six_has_eleven_high_neighbor c hH hAlpha hSpokes hwH hw10 hw6 hLocal
    have hrH := (mem_inter.mp hrC).2
    have h11case : r = u ∨ r = v := by
      by_contra hn
      have hh := rank_twelve_eleven_four_pair_other_grade_le_ten c hH hAlpha hSpokes
        huH hu11 hu4 hvH hvu hv11 hv4 hrH (by tauto) (by tauto)
      omega
    have hwr := (mem_filter.mp (mem_inter.mp hrC).1).2
    rcases h11case with he | he
    · subst r
      exact hwB (mem_filter.mpr ⟨mem_univ _, ⟨hwr.1.symm, fun ⟨z, huz, hwz⟩ => hwr.2 ⟨z, hwz, huz⟩⟩⟩)
    · subst r
      exact hwv ⟨hwr.1.symm, fun ⟨z, hvz, hwz⟩ => hwr.2 ⟨z, hwz, hvz⟩⟩
  obtain ⟨ I, hI, hStep ⟩ := exists_ordinary_enlargement_step hC hNot
  have hI11 : I.card = 11 := by rw [hStep.size, hC10]
  have hOld : bareContacts G (C \ H) w = 6 := by
    have he : bareContacts G (C \ H) w = spokes G H w := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [C, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G C w = 10 := by
    change (C.filter (Bare G w)).card = 10
    have he : C.filter (Bare G w) = C := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hC10]
  have hDrop := low_contacts_drop_at_most_one (H := H) w hStep
  have hAllDrop := low_contacts_drop_at_most_one (H := ∅) w hStep
  simp only [sdiff_empty] at hAllDrop
  have hRet : 5 ≤ bareContacts G (I \ H) w := by omega
  have hTotal : 9 ≤ bareContacts G I w := by omega
  have hChain : EnlargementChain C I 1 := .step hStep.size hStep.lost (.refl I)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  have hSix : (I ∩ H).card = 6 := by
    by_contra hn
    have hs : (I ∩ H).card ≤ 5 := by omega
    exact rank_twelve_no_eleven_five_highs_five_low_seven_total c hH hAlpha hSpokes hwH hI hI11 hs hRet (by omega)
  have hLost : ((C ∩ H) \ I).card = 0 := by omega
  have hKeep : C ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hLost)
  have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hwH hI hI11 hRet
  have huI : u ∉ I := by
    intro huI
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨ huI, huH ⟩)
    omega
  have hvI : v ∉ I := by
    intro hvI
    have hh := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvI, hvH⟩)
    omega
  have hwI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) w)
  have hLocal := retained_contacts_local_of_successor_cap hwH hI (k := 2) (by omega)
    (fun J hJ hJsize hwJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hwJ)
  let T := I ∩ H
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 + (7 - spokes G H x) := by
    intro x hx
    exact rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes (mem_inter.mp hx).2
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hwI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card = 6 at hSix
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hDelta
  have hBound : (∑ x ∈ T, (9 + (7 - spokes G H x))) ≤ 56 := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hSix]
    omega
  have hSumForm : (∑ x ∈ T, (9 + (7 - spokes G H x))) = 54 + (∑ x ∈ T, (7 - spokes G H x)) := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, hSix]
  have hEq : (∑ x ∈ T, bareDegree G x) = ∑ x ∈ T, (9 + (7 - spokes G H x)) := by omega
  have hAllEq := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hType : ∀ x ∈ T, (bareDegree G x = 9 ∧ spokes G H x = 7) ∨
      (bareDegree G x = 10 ∧ spokes G H x = 6) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxI := (mem_inter.mp hx).1
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxv : x ≠ v := fun he => hvI (he ▸ hxI)
    have hCap := rank_twelve_eleven_four_pair_other_grade_le_ten c hH hAlpha hSpokes
      huH hu11 hu4 hvH hvu hv11 hv4 hxH hxu hxv
    have hs := hSpokes x hxH
    have hd := single_le_sum (s := T) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have he := hAllEq x hx
    omega
  exact ⟨ I, hI, hLocal, hI11, hSix, huI, hKeep, hRet, hTotal, hType ⟩

#print axioms rank_twelve_eleven_four_pair_outside_d_successor
end Erdos151.Order67
