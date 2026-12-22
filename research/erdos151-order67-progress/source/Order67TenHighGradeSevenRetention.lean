import Order67TenHighTwelveGradeCaps

/-! Extra bare excess in width-five replacements about small grade-seven centers. -/
namespace Erdos151.Order67.TenHighThirteen

open Finset SimpleGraph

noncomputable section

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem nine_width_five_impossible_near_three_high_spokes_of_at_most_eleven
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card ≤ 11) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → 3 ≤ bareContacts G H v)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I)
    (huHigh : bareContacts G H u ≤ 3) (hKeep : 5 ≤ bareContacts G I u) : False := by
  let S := I ∩ H
  let U := (H \ I).erase u
  let excess := ∑ v ∈ univ \ I, (bareContacts G I v - 2)
  have hFloor := effective_floor_at_local_nine hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)) hI9
  change 52 ≤ effective G I at hFloor
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + excess at hRaw
  have hCap := independent_bare_sum_high_low_cap hLowGrade (I := I)
    (fun x hx => hGrade x (mem_inter.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := card_sdiff_add_card_inter H I
  rw [inter_comm H I] at hHigh
  change (I \ H).card + S.card = I.card at hPart
  change (H \ I).card + S.card = H.card at hHigh
  change _ ≤ 5 * (I \ H).card + 7 * S.card at hCap
  change S.card ≤ 5 at hWidth
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hCharge : bareContacts G I u - 2 ≤ excess :=
    single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  have hS5 : S.card = 5 := by omega
  have hExcess3 : excess ≤ 3 := by omega
  have hAll (v : Fin 67) (hv : v ∈ S) : bareDegree G v = 7 := by
    by_contra hNot
    have hAt := hGrade v (mem_inter.mp hv).2
    have hRest := sum_le_sum (s := S.erase v) (g := fun _ => 7)
      (fun x hx => hGrade x (mem_inter.mp (mem_of_mem_erase hx)).2)
    rw [sum_const, smul_eq_mul, card_erase_of_mem hv, hS5] at hRest
    have hDelete := sum_erase_add S (bareDegree G) hv
    have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
      (fun x hx => hLowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const, smul_eq_mul] at hLow
    have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
    change (∑ x ∈ I \ (I ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hSplit
    rw [sdiff_inter_self_left] at hSplit
    omega
  have hSupply := sum_le_sum (s := S) (f := fun _ => 3)
    (fun v hv => hSeven v (mem_inter.mp hv).2 (hAll v hv))
  rw [sum_const, smul_eq_mul, hS5, sum_bareContacts_comm (G := G) S H] at hSupply
  have hNoInternal (v : Fin 67) (hv : v ∈ I ∩ H) : bareContacts G S v = 0 := by
    change (S.filter (Bare G v)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    have hvw := (mem_filter.mp hw).2.1
    exact hI (mem_inter.mp hv).1 (mem_inter.mp (mem_filter.mp hw).1).1 hvw.ne hvw
  have hSelectedZero : (∑ v ∈ I ∩ H, bareContacts G S v) = 0 := by
    exact sum_eq_zero hNoInternal
  have hSplit := sum_sdiff (f := fun v => bareContacts G S v)
    (show H ∩ I ⊆ H from inter_subset_left)
  rw [sdiff_inter_self_left, inter_comm H I, hSelectedZero, add_zero] at hSplit
  rw [← hSplit] at hSupply
  have hOutside := sum_erase_add (H \ I) (fun v => bareContacts G S v) huOut
  change (∑ v ∈ U, bareContacts G S v) + bareContacts G S u = _ at hOutside
  have hU5 : U.card ≤ 5 := by
    have := card_erase_of_mem huOut
    change U.card = (H \ I).card - 1 at this
    omega
  have hCenter := (bareContacts_mono_of_subset (G := G) (S := S) (T := H) inter_subset_right u)
  have hCross : (∑ v ∈ U, bareContacts G S v) ≤
      2 * U.card + ∑ v ∈ U, (bareContacts G I v - 2) := by
    have hAt (v : Fin 67) (_ : v ∈ U) :
        bareContacts G S v ≤ 2 + (bareContacts G I v - 2) := by
      have := bareContacts_mono_of_subset (G := G) (S := S) (T := I) inter_subset_left v
      omega
    have hSum := sum_le_sum hAt
    simpa [sum_add_distrib, Nat.mul_comm] using hSum
  have huOmit : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
  have hUsub : U ⊆ (univ \ I).erase u := fun v hv =>
    mem_erase.mpr ⟨ne_of_mem_erase hv,
      mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp (mem_of_mem_erase hv)).2⟩⟩
  have hExtra :
      (∑ v ∈ U, (bareContacts G I v - 2)) ≤
        ∑ v ∈ (univ \ I).erase u, (bareContacts G I v - 2) :=
    sum_le_sum_of_subset_of_nonneg hUsub (fun _ _ _ => Nat.zero_le _)
  have hExcessSplit := sum_erase_add (univ \ I) (fun v => bareContacts G I v - 2) huOmit
  change _ + _ = excess at hExcessSplit
  omega

theorem Context.nine_width_five_impossible_near_three_high_spokes (c : Context G H)
    (hAlpha : G.indepNum = 9) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 7)
    (hSeven : ∀ v ∈ H, bareDegree G v = 7 → 3 ≤ bareContacts G H v)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I)
    (huHigh : bareContacts G H u ≤ 3) (hKeep : 5 ≤ bareContacts G I u) : False :=
  nine_width_five_impossible_near_three_high_spokes_of_at_most_eleven c.fourFree c.no14
    (by rw [c.ten]; decide) c.lowGrade hAlpha hGrade hSeven hI hI9 hWidth hu huI huHigh hKeep

#print axioms nine_width_five_impossible_near_three_high_spokes_of_at_most_eleven
#print axioms Context.nine_width_five_impossible_near_three_high_spokes

end

end Erdos151.Order67.TenHighThirteen
