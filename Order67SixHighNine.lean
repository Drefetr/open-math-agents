import Order67AtMostFourHighVerifiedFloors
import Order67LowSpokesAtNine
import Order67SixHighNineTerminal

/-! The six-high case at ordinary independence nine. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
private theorem bare_nine_neighborhood_has_four_highs {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    {u : Fin 67} (hu9 : bareDegree G u = 9) :
    4 ≤ ((univ.filter (Bare G u)) ∩ H).card := by
  let B := univ.filter (Bare G u)
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp hu).2.1
  have hContacts : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hCharge := single_le_sum (s := univ \ B) (f := fun y => bareContacts G B y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  rw [hContacts] at hCharge
  have hCap := independent_bare_sum_high_low_cap (I := B) hLow
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  have hPart := card_sdiff_add_card_inter B H
  have hMinimum := hFloor B hB hB9
  change 4 ≤ (B ∩ H).card
  omega

open Classical in
private theorem six_highs_grade_nine_sees_every_peer {G : SimpleGraph (Fin 67)}
    {H : Finset (Fin 67)} (hH : H.card = 6) (hAlpha : G.indepNum = 9)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hFloor : ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 9 →
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2)
    {u : Fin 67} (hu9 : bareDegree G u = 9) :
    H.erase u ⊆ univ.filter (Bare G u) := by
  let B := univ.filter (Bare G u)
  have huH : u ∈ H := by
    by_contra hu
    have := hLow u hu
    omega
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hB9 : B.card = 9 := hu9
  have huB : u ∉ B := fun hu => G.irrefl (mem_filter.mp hu).2.1
  have hFour : 4 ≤ (B ∩ H).card := bare_nine_neighborhood_has_four_highs hAlpha hLow hFloor hu9
  have hHighPart : (H \ B).card + (B ∩ H).card = 6 := by
    rw [inter_comm B H, card_sdiff_add_card_inter, hH]
  have hLeaf (x : Fin 67) (hx : x ∈ B ∩ H) : bareDegree G x ≤ 8 := by
    by_contra! hxBig
    have hxCap := bare_degree_le_independence_number G x
    have hx9 : bareDegree G x = 9 := by omega
    have hxFour := bare_nine_neighborhood_has_four_highs hAlpha hLow hFloor hx9
    have hxSub : (univ.filter (Bare G x)) ∩ H ⊆ H \ B := by
      intro y hy
      have hxy := (mem_filter.mp (mem_inter.mp hy).1).2.1
      exact mem_sdiff.mpr ⟨(mem_inter.mp hy).2, fun hyB => hB (mem_inter.mp hx).1 hyB hxy.ne hxy⟩
    have hxCount := card_le_card hxSub
    omega
  have hCap := independent_bare_sum_high_low_cap (I := B) hLow hLeaf
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  have hPart := card_sdiff_add_card_inter B H
  have hMinimum := hFloor B hB hB9
  have hContacts : bareContacts G B u = 9 := by
    change (B.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2), hB9]
  have hCharge := single_le_sum (s := univ \ B) (f := fun y => bareContacts G B y - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huB⟩)
  rw [hContacts] at hCharge
  have hFive : 5 ≤ (B ∩ H).card := by omega
  have hSub : B ∩ H ⊆ H.erase u := by
    intro x hx
    obtain ⟨hxB, hxH⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨fun he => huB (he ▸ hxB), hxH⟩
  have hSize : (H.erase u).card = 5 := by rw [card_erase_of_mem huH, hH]
  have hExact := eq_of_subset_of_card_le hSub (by omega)
  intro x hx
  exact (mem_inter.mp (hExact.symm ▸ hx)).1

open Classical in
theorem six_highs_independence_nine_impossible {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 6) (hAlpha : G.indepNum = 9)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) : False := by
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v) (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hFloor (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      52 ≤ ∑ y ∈ univ \ I, min (bareContacts G I y) 2 :=
    effective_floor_at_local_nine hG hNo14 hI (ordinary_local_of_maximum_independent hI (by omega)) hI9
  have hRank (I : Finset (Fin 67)) (hI : G.IsIndepSet I) (hI9 : I.card = 9) :
      3 ≤ (I ∩ H).card := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    have hPart := card_sdiff_add_card_inter I H
    have hMinimum := hFloor I hI hI9
    have hCap9 := independent_bare_sum_high_low_cap (I := I) hLow
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
    by_contra! hFew
    have hTwo : (I ∩ H).card = 2 := by omega
    have hGrade (u : Fin 67) (hu : u ∈ I ∩ H) : bareDegree G u ≤ 8 := by
      by_contra! huBig
      have huCap := bare_degree_le_independence_number G u
      have hu9 : bareDegree G u = 9 := by omega
      have hStar := six_highs_grade_nine_sees_every_peer hH hAlpha hLow hFloor hu9
      have hOther : 0 < ((I ∩ H).erase u).card := by
        rw [card_erase_of_mem hu, hTwo]
        decide
      obtain ⟨v, hv⟩ := card_pos.mp hOther
      obtain ⟨hvu, hvIH⟩ := mem_erase.mp hv
      obtain ⟨hvI, hvH⟩ := mem_inter.mp hvIH
      have huv := (mem_filter.mp (hStar (mem_erase.mpr ⟨hvu, hvH⟩))).2.1
      exact hI (mem_inter.mp hu).1 hvI huv.ne huv
    have hCap8 := independent_bare_sum_high_low_cap (I := I) hLow hGrade
    omega
  have hSpokes := nine_high_rank_three_forces_six_low_spokes hG (by omega : H.card ≤ 7) hDegree hRank
  have hGrade (u : Fin 67) (_hu : u ∈ H) : bareDegree G u ≤ 7 :=
    six_highs_bare_degree_le_seven_of_low_spokes hG hH hDegree hLow hSpokes hFloor u
  have hAvoid (u : Fin 67) (hu : u ∈ H) :
      ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 9 ∧ u ∉ I := by
    obtain ⟨C, hSub, hC6⟩ := exists_subset_card_eq (hHigh u hu)
    have hC : G.IsIndepSet C := (bareNeighbors_independent G univ u).mono (coe_subset.mpr hSub)
    exact six_independent_neighbors_force_avoiding_nine hG hDegree hC hC6
      (fun v hv => (mem_filter.mp (hSub hv)).2.1)
  exact six_highs_false_of_avoidable_nines hH hLow hGrade hSpokes hFloor hAvoid

#print axioms six_highs_independence_nine_impossible

end Erdos151.Order67
