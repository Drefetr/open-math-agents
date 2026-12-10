import Order67ThirteenHighTwelveNoEightThreePAOmittedTenSaturation

/-! An omitted exterior ten forces the A anchor out of a maximum twelve. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_a_omitted_ten_omits_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : a ∉ I := by
  intro haI
  let U := H \ T
  let O := U \ I
  let N := U.filter (Bare G x)
  let A := U.filter (Bare G a)
  let W := I ∩ U
  let S := I ∩ H
  have haFew : bareContacts G U a ≤ 2 := by change bareContacts G U a = 2 at haTwo; omega
  have hxI := rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hxU hx10
  have hSat := rank_twelve_three_p_a_omitted_ten_saturation c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hO := rank_twelve_three_p_a_maximum_omitted_sharp c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected
  change O.card ≤ if a ∈ I then 2 else 1 at hO
  have hxO : x ∈ O := mem_sdiff.mpr ⟨ hxU, hxI ⟩
  have hAsub : A ⊆ O := by
    intro z hz
    have hzU := (mem_filter.mp hz).1
    have haz := (mem_filter.mp hz).2
    have hzI : z ∉ I := by
      intro hzI
      exact (hI haI hzI haz.1.ne) haz.1
    exact mem_sdiff.mpr ⟨ hzU, hzI ⟩
  have hA2 : A.card = 2 := haTwo
  have hO2 : O.card = 2 := by
    have hc := card_le_card hAsub
    simp only [haI, if_true] at hO
    omega
  have hYpos : (O.erase x).Nonempty := card_pos.mp (by rw [card_erase_of_mem hxO, hO2]; omega)
  obtain ⟨ y, hy ⟩ := hYpos
  have hyNe := ne_of_mem_erase hy
  have hyO := mem_of_mem_erase hy
  have hyU := (mem_sdiff.mp hyO).1
  have hyI := (mem_sdiff.mp hyO).2
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyu : y ≠ u := by intro he; subst y; exact hyT huT
  have hNselected : N ⊆ I := by
    intro z hz
    have hzU := (mem_filter.mp hz).1
    have hxz := (mem_filter.mp hz).2
    by_contra hzI
    have hzO : z ∈ O := mem_sdiff.mpr ⟨ hzU, hzI ⟩
    exact (rank_twelve_three_p_a_omitted_exterior_no_bare_edge hI haTwo hO hxO hzO) hxz
  have hNx : bareContacts G W x = 3 := by
    have he : W.filter (Bare G x) = N := by
      ext z
      simp only [W, N, mem_filter, mem_inter]
      constructor
      . intro hz; exact ⟨ hz.1.2, hz.2 ⟩
      . intro hz; exact ⟨ ⟨ hNselected (mem_filter.mpr hz), hz.1 ⟩, hz.2 ⟩
    unfold bareContacts
    rw [he]
    exact hSat.2.2.2.1
  have hCost : ∀ z ∈ W, bareContacts G U z ≤ (7 - spokes G H z) + (if z = w then 1 else 0) := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hzH
    have hb9 : bareDegree G z ≤ 9 := by
      by_contra! hn
      have he : bareDegree G z = 10 := by omega
      exact (rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes hTH hT4 haT huT huI
        hwU hwCross hCross haFew hI hI12 hSelected hzU he) hzI
    have hPart := bareContacts_partition (G := G) (I := H) (H := T) z
    rw [inter_eq_right.mpr hTH] at hPart
    change bareContacts G U z + bareContacts G T z = bareContacts G H z at hPart
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) z).1
    have hHigh : bareContacts G H z = (ManyHigh.bareRow G z ∩ H).card := by
      unfold bareContacts ManyHigh.bareRow
      congr 1
      ext q
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    have hs := hSpokes z hzH
    by_cases he : z = w
    . subst z; simp only [if_true]; omega
    . have hc := hCross z hzU he
      simp only [he, if_false]
      omega
  have hWsub : W ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨ (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).1 ⟩
  have hDelta := hSat.2.2.2.2.2.1
  change (∑ z ∈ S, (7 - spokes G H z)) = 2 at hDelta
  have hDsub := sum_le_sum_of_subset_of_nonneg (s := W) (t := S)
    (f := fun z => 7 - spokes G H z) hWsub (by intros; omega)
  have hSupply : (∑ z ∈ W, bareContacts G U z) ≤ 3 := by
    have hs := sum_le_sum hCost
    rw [sum_add_distrib] at hs
    have hOne : (∑ z ∈ W, if z = w then 1 else 0) ≤ 1 := by
      rw [← sum_filter]
      have hsub : W.filter (fun z => z = w) ⊆ ({w} : Finset (Fin 67)) := by
        intro z hz
        simpa using (mem_filter.mp hz).2
      have hc := card_le_card hsub
      simp only [card_singleton] at hc
      simpa using hc
    omega
  have hPairSub : ({x,y} : Finset (Fin 67)) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    . exact hxU
    . exact hyU
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({x,y} : Finset (Fin 67))) (t := U)
    (f := fun z => bareContacts G W z) hPairSub (by intros; omega)
  simp [Ne.symm hyNe] at hPair
  rw [sum_bareContacts_comm U W] at hPair
  have hyZero : bareContacts G W y = 0 := by omega
  have huH := hTH huT
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ huH, huI ⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u ≤
    5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ z ∈ S, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ S, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ S, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hs := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hI12, hH, hDelta] at hBudget
  have hShort : markedShortage G H I u = 0 := by omega
  have hTerm := single_le_sum (s := (H \ I).erase u) (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ hyu, mem_sdiff.mpr ⟨ hyH, hyI ⟩ ⟩)
  change 2 - bareContacts G S y ≤ markedShortage G H I u at hTerm
  rw [hShort] at hTerm
  have hLower : 2 ≤ bareContacts G S y := by omega
  have hPart := bareContacts_partition (G := G) (I := S) (H := T) y
  have hSW : S \ T = W := by ext z; simp [S, W, U, and_assoc, and_left_comm, and_comm]
  have hST : S ∩ T ⊆ ({a} : Finset (Fin 67)) := by
    intro z hz
    exact hSelected (mem_inter.mpr ⟨ (mem_inter.mp (mem_inter.mp hz).1).1, (mem_inter.mp hz).2 ⟩)
  have hTOne := card_le_card (filter_subset_filter (Bare G y) hST)
  have hSingleton : (({a} : Finset (Fin 67)).filter (Bare G y)).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (by simp)
  change bareContacts G (S ∩ T) y ≤ (({a} : Finset (Fin 67)).filter (Bare G y)).card at hTOne
  rw [hSW] at hPart
  omega

#print axioms rank_twelve_three_p_a_omitted_ten_omits_anchor
end Erdos151.Order67
