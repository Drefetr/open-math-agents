import Order67ThirteenHighTwelveNoEightThreePAExceptionUniqueTen

/-! A retained XI cannot omit two exterior highs when one has three selected links. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_a_eleven_two_omitted_three_links_impossible
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {p w x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hpT : p ∈ T) (hpI : p ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hRet : 4 ≤ bareContacts G (I \ H) p)
    (hTnone : I ∩ T = ∅)
    (hGrade : ∀ z ∈ I ∩ (H \ T), bareDegree G z ≤ 9)
    (hxU : x ∈ H \ T) (hyU : y ∈ H \ T) (hyI : y ∉ I) (hyx : y ≠ x)
    (hxThree : bareContacts G (I ∩ (H \ T)) x = 3) : False := by
  let U := H \ T
  let W := I ∩ U
  let S := I ∩ H
  have hpH := hTH hpT
  have hCost : ∀ z ∈ W, bareContacts G U z ≤ (7 - spokes G H z) + (if z = w then 1 else 0) := by
    intro z hz
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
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
    have hg := hGrade z hz
    have hs := hSpokes z hzH
    by_cases he : z = w
    . subst z; simp only [if_true]; omega
    . have hc := hCross z hzU he
      simp only [he, if_false]
      omega
  have hWsub : W ⊆ S := by
    intro z hz
    exact mem_inter.mpr ⟨ (mem_inter.mp hz).1, (mem_sdiff.mp (mem_inter.mp hz).2).1 ⟩
  have hDsub := sum_le_sum_of_subset_of_nonneg (s := W) (t := S)
    (f := fun z => 7 - spokes G H z) hWsub (by intros; omega)
  have hSupply : (∑ z ∈ W, bareContacts G U z) ≤ (∑ z ∈ S, (7 - spokes G H z)) + 1 := by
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
  simp [Ne.symm hyx] at hPair
  rw [sum_bareContacts_comm U W] at hPair
  change bareContacts G W x = 3 at hxThree
  have hyH := (mem_sdiff.mp hyU).1
  have hyT := (mem_sdiff.mp hyU).2
  have hyp : y ≠ p := by intro he; subst y; exact hyT hpT
  have hLocal := retained_contacts_local_of_successor_cap hpH hI (k := 2) (by omega)
    (fun J hJ hJsize hpJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha hSpokes hJ (by omega) hpJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hpH, hpI ⟩)
  change effective G I + bareContacts G (I \ H) p + spokeDeficit G H I + markedShortage G H I p ≤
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
  rw [hDef, hI11, hH] at hBudget
  have hTerm := single_le_sum (s := (H \ I).erase p) (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ hyp, mem_sdiff.mpr ⟨ hyH, hyI ⟩ ⟩)
  change 2 - bareContacts G S y ≤ markedShortage G H I p at hTerm
  have hSW : S = W := by
    ext z
    simp only [S, W, U, mem_inter, mem_sdiff]
    constructor
    . intro hz
      have hzT : z ∉ T := by
        intro hzT
        have hzEmpty : z ∈ I ∩ T := mem_inter.mpr ⟨ hz.1, hzT ⟩
        rw [hTnone] at hzEmpty
        simpa using hzEmpty
      exact ⟨ hz.1, hz.2, hzT ⟩
    . intro hz; exact ⟨ hz.1, hz.2.1 ⟩
  rw [hSW] at hTerm
  omega

#print axioms rank_twelve_three_p_a_eleven_two_omitted_three_links_impossible
end Erdos151.Order67
