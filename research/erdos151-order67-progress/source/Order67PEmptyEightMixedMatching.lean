import Order67PEmptyEightMixedProfiles

/-! Count internal pairs from the isolate-free mixed terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

private theorem matching_endpoints_le_two_omitted
    {α : Type} [DecidableEq α] (P J : Finset α) (mate : α → α)
    (hP : ∀ x ∈ P, mate x ∈ P)
    (hInv : ∀ x ∈ P, mate (mate x) = x)
    (hOutside : ∀ x ∈ P, x ∈ J → mate x ∉ J) :
    P.card ≤ 2 * (P \ J).card := by
  let M := P ∩ J
  let N := P \ J
  have hMN : M.card ≤ N.card := by
    apply card_le_card_of_injOn mate
    · intro x hx
      exact mem_sdiff.mpr ⟨hP x (mem_inter.mp hx).1,
        hOutside x (mem_inter.mp hx).1 (mem_inter.mp hx).2⟩
    · intro x hx y hy hxy
      calc
        x = mate (mate x) := (hInv x (mem_inter.mp hx).1).symm
        _ = mate (mate y) := congrArg mate hxy
        _ = y := hInv y (mem_inter.mp hy).1
  have hPart := card_sdiff_add_card_inter P J
  change (P \ J).card + (P ∩ J).card = P.card at hPart
  change (P ∩ J).card ≤ (P \ J).card at hMN
  change P.card ≤ 2 * (P \ J).card
  omega

open Classical in
theorem noP_eight_mixed_internal_pair_count_le_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    ∃ m : ℕ, m ≤ 2 ∧
      2 * m + (∑ x ∈ H \ H.filter (fun y => spokes G H y = 8),
        bareContacts G (H.filter (fun y => spokes G H y = 8)) x) = 8 := by
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  let Pairs := U.filter (fun u => bareContacts G U u = 1)
  have hUH : U ⊆ H := filter_subset _ _
  have hUcard : U.card = 8 := hCount
  have hXeq : X = H \ U := rfl
  have hOne : ∀ u ∈ U, bareContacts G H u = 1 :=
    fun u hu => noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH
      hLow hSpokes hAlpha hP hCount u (mem_filter.mp hu).1 (mem_filter.mp hu).2
  obtain ⟨u,hu,v,hv,huv⟩ := (noP_eight_forced_mixed_configuration
    hG hNo14 hH hLow hSpokes hAlpha hP hCount).1
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hvH,hvX⟩ := mem_sdiff.mp hv
  have hv8 : spokes G H v ≠ 8 := by
    intro h
    exact hvX (mem_filter.mpr ⟨hvH,h⟩)

  have hPart (w : Fin 67) (hw : w ∈ U) :
      bareContacts G U w + bareContacts G X w = 1 := by
    have ht := bareContacts_partition (G := G) (I := H) (H := U) w
    rw [inter_eq_right.mpr hUH, ← hXeq] at ht
    rw [hOne w hw] at ht
    omega
  have hPsum : (∑ w ∈ U, bareContacts G U w) = Pairs.card := by
    calc
      _ = ∑ w ∈ U, (if w ∈ Pairs then 1 else 0) := by
        apply sum_congr rfl
        intro w hw
        have hle : bareContacts G U w ≤ 1 := by
          have hm := card_le_card (filter_subset_filter (Bare G w) hUH)
          change bareContacts G U w ≤ bareContacts G H w at hm
          rw [hOne w hw] at hm
          exact hm
        by_cases hp : w ∈ Pairs
        · simp [hp,(mem_filter.mp hp).2]
        · have hz : bareContacts G U w = 0 := by
            have hn : bareContacts G U w ≠ 1 := by
              intro h
              exact hp (mem_filter.mpr ⟨hw,h⟩)
            omega
          simp [hp,hz]
      _ = Pairs.card := by
        have hSub : Pairs ⊆ U := filter_subset _ _
        simp [inter_eq_right.mpr hSub]

  have hSumPart :
      (∑ w ∈ U, bareContacts G U w) + (∑ w ∈ U, bareContacts G X w) = U.card := by
    calc
      _ = ∑ w ∈ U, (bareContacts G U w + bareContacts G X w) := by
        rw [sum_add_distrib]
      _ = ∑ w ∈ U, (1 : ℕ) := by
        apply sum_congr rfl
        intro w hw
        exact hPart w hw
      _ = U.card := by simp
  have hLeafSwap :
      (∑ w ∈ U, bareContacts G X w) =
        ∑ x ∈ X, bareContacts G U x := (sum_bareContacts_comm X U).symm
  obtain ⟨m,hmInc⟩ := eight_spoke_pair_leaf_incidence hUH hXeq hUcard hOne
  have hPairCard : Pairs.card = 2 * m := by
    rw [hPsum,hUcard,hLeafSwap] at hSumPart
    omega

  obtain ⟨J,hJ,hLocal,hvJ,huJ,hJcard,hJH,hRet,hSlack,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP
      hCount huH hu8 hvH hv8 huv
  have huU : u ∈ U := hu
  have hUomit : (U \ J).card = 8 - (J ∩ U).card := by
    have hCard := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hUcard] at hCard
    omega
  have huOmit : u ∈ U \ J := mem_sdiff.mpr ⟨huU,huJ⟩
  have huNotPairs : u ∉ Pairs := by
    intro hmem
    have huInner := (mem_filter.mp hmem).2
    have hExternal : 0 < bareContacts G X u := by
      apply card_pos.mpr
      exact ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
    have hOuter : bareContacts G U u ≤ bareContacts G H u :=
      card_le_card (filter_subset_filter (Bare G u) hUH)
    rw [hOne u huU] at hOuter
    have hRootPart := hPart u huU
    omega
  let omittedPairs := Pairs \ J
  have hOmitSub : omittedPairs ⊆ (U \ J).erase u := by
    intro x hx
    have hxP := (mem_sdiff.mp hx).1
    have hxJ := (mem_sdiff.mp hx).2
    have hxU := (mem_filter.mp hxP).1
    have hxNe : x ≠ u := by
      intro heq
      subst x
      exact huNotPairs hxP
    exact mem_erase.mpr ⟨hxNe,mem_sdiff.mpr ⟨hxU,hxJ⟩⟩

  let V := {x : Fin 67 // x ∈ Pairs}
  let Q := Pairs.attach
  let QJ := Q.filter (fun a => a.val ∈ J)
  have hUnique (a : V) : ∃! b : V, Bare G a.val b.val := by
    have haP : a.val ∈ Pairs := a.property
    have haU := (mem_filter.mp haP).1
    have haOne := (mem_filter.mp haP).2
    obtain ⟨b,hb⟩ := card_eq_one.mp haOne
    have hbMem : b ∈ U.filter (Bare G a.val) := by rw [hb]; simp
    obtain ⟨hbU,hBare⟩ := mem_filter.mp hbMem
    have hRev : Bare G b a.val := ⟨hBare.1.symm,by
      rintro ⟨w,hwb,hwa⟩
      exact hBare.2 ⟨w,hwa,hwb⟩⟩
    have hbP : b ∈ Pairs := by
      apply mem_filter.mpr
      refine ⟨hbU,?_⟩
      have hPos : 0 < bareContacts G U b := card_pos.mpr ⟨a.val,mem_filter.mpr ⟨haU,hRev⟩⟩
      have hMono : bareContacts G U b ≤ bareContacts G H b :=
        card_le_card (filter_subset_filter (Bare G b) hUH)
      have hbOne := hOne b hbU
      omega
    refine ⟨⟨b,hbP⟩,hBare,?_⟩
    intro c hc
    apply Subtype.ext
    have hcMem : c.val ∈ U.filter (Bare G a.val) :=
      mem_filter.mpr ⟨(mem_filter.mp c.property).1,hc⟩
    rw [hb] at hcMem
    exact mem_singleton.mp hcMem
  let mate : V → V := fun a => Classical.choose (hUnique a)
  have hMate (a : V) : Bare G a.val (mate a).val := (Classical.choose_spec (hUnique a)).1
  have hMateP (a : V) : (mate a).val ∈ Pairs := (mate a).property
  have hMateInv (a : V) : mate (mate a) = a := by
    have hRev : Bare G (mate a).val a.val :=
      ⟨(hMate a).1.symm,by
        rintro ⟨w,hwa,hwm⟩
        exact (hMate a).2 ⟨w,hwm,hwa⟩⟩
    exact ((Classical.choose_spec (hUnique (mate a))).2 a hRev).symm
  have hPairBound := matching_endpoints_le_two_omitted Q QJ
    (fun a => mate a)
    (by intro a ha; simpa [Q] using (mate a).property)
    (by intro a ha; exact hMateInv a)
    (by
      intro a ha haJ
      have haP : a.val ∈ Pairs := by simpa [Q] using ha
      have hAB := hMate ⟨a.val,haP⟩
      intro hMateJ
      have haInside : a.val ∈ J := (mem_filter.mp haJ).2
      have hMateInside : (mate ⟨a.val,haP⟩).val ∈ J :=
        (mem_filter.mp hMateJ).2
      have hAdj := hAB.1
      exact hJ haInside hMateInside hAdj.ne hAdj)
  have hQomitLe : (Q \ QJ).card ≤ ((U \ J).erase u).card := by
    apply card_le_card_of_injOn (fun a : V => a.val)
    · intro a ha
      obtain ⟨haQ,haJ⟩ := mem_sdiff.mp ha
      have haP : a.val ∈ Pairs := by simpa [Q] using haQ
      have haNotJ : a.val ∉ J := by
        intro hx
        exact haJ (mem_filter.mpr ⟨haQ,hx⟩)
      have haNe : a.val ≠ u := by
        intro heq
        apply huNotPairs
        simpa [heq] using haP
      exact mem_erase.mpr ⟨haNe,mem_sdiff.mpr ⟨(mem_filter.mp haP).1,haNotJ⟩⟩
    · intro a ha b hb hab
      exact Subtype.ext hab
  have hPairsCardLe : Pairs.card ≤ 2 * ((U \ J).erase u).card := by
    have hQcard : Q.card = Pairs.card := card_attach
    have hb := hPairBound
    rw [hQcard] at hb
    calc
      Pairs.card ≤ 2 * (Q \ QJ).card := hb
      _ ≤ 2 * ((U \ J).erase u).card := Nat.mul_le_mul_left 2 hQomitLe
  rcases hCases with ⟨hk5,_⟩ | ⟨hk6,_,_,_⟩
  · have hOmitSize : ((U \ J).erase u).card = 2 := by
      rw [card_erase_of_mem huOmit,hUomit,hk5]
    have hmLe : m ≤ 2 := by rw [hPairCard] at hPairsCardLe; omega
    refine ⟨m,hmLe,hmInc⟩
  · have hOmitSize : ((U \ J).erase u).card = 1 := by
      rw [card_erase_of_mem huOmit,hUomit,hk6]
    have hmLe : m ≤ 2 := by rw [hPairCard] at hPairsCardLe; omega
    refine ⟨m,hmLe,hmInc⟩

#print axioms noP_eight_mixed_internal_pair_count_le_two

open Classical in
theorem noP_eight_mixed_exact_leaf_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    ∃ m : ℕ, m ≤ 2 ∧
      2 * m + (∑ x ∈ H \ H.filter (fun y => spokes G H y = 8),
        bareContacts G (H.filter (fun y => spokes G H y = 8)) x) = 8 ∧
      let U := H.filter (fun y => spokes G H y = 8)
      let X := H \ U
      let N0 := X.filter (fun x => bareContacts G U x = 0)
      let N1 := X.filter (fun x => bareContacts G U x = 1)
      let N2 := X.filter (fun x => bareContacts G U x = 2)
      (m = 0 ∧ ((N0.card = 1 ∧ N1.card = 0 ∧ N2.card = 4) ∨
        (N0.card = 0 ∧ N1.card = 2 ∧ N2.card = 3))) ∨
      (m = 1 ∧ ((N0.card = 2 ∧ N1.card = 0 ∧ N2.card = 3) ∨
        (N0.card = 1 ∧ N1.card = 2 ∧ N2.card = 2) ∨
        (N0.card = 0 ∧ N1.card = 4 ∧ N2.card = 1))) ∨
      (m = 2 ∧ ((N0.card = 3 ∧ N1.card = 0 ∧ N2.card = 2) ∨
        (N0.card = 2 ∧ N1.card = 2 ∧ N2.card = 1) ∨
        (N0.card = 1 ∧ N1.card = 4 ∧ N2.card = 0))) := by
  let U := H.filter (fun y => spokes G H y = 8)
  let X := H \ U
  obtain ⟨m,hm,hInc⟩ := noP_eight_mixed_internal_pair_count_le_two
    hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hXcard : X.card = 5 := by
    have hUH : U ⊆ H := filter_subset _ _
    rw [card_sdiff_of_subset hUH,hH,hCount]
  have hLeaf (x : Fin 67) (hx : x ∈ X) : bareContacts G U x ≤ 2 :=
    noP_eight_mixed_leaf_center_bound hG hNo14 hH hLow hSpokes hAlpha
      hP hCount hx
  refine ⟨m,hm,hInc,?_⟩
  exact eight_spoke_center_profile_counts hXcard hInc hm hLeaf

#print axioms noP_eight_mixed_exact_leaf_profiles

end Erdos151.Order67.ThirteenHighThirteen
