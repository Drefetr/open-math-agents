import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalAElevenExact

/-! The retained triple propagates to an independent external quartet. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_quartet
    {G : SimpleGraph (Fin 67)} {H T : Finset (Fin 67)} {u w s q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hT3 : T.card = 3) (hIndT : G.IsIndepSet T)
    (hSub : T ⊆ (H \ bareRow G u).erase u)
    (hwT : w ∈ T) (hw9 : bareDegree G w = 9) (hw7 : spokes G H w = 7)
    (hs : s ∈ bareRow G u ∩ H) (hws : Bare G w s)
    (hqT : q ∈ T) (hq10 : bareDegree G q = 10) (hq5 : spokes G H q ≤ 5) :
    G.IsIndepSet ((H \ bareRow G u).erase u) ∧
    ∀ x ∈ ((H \ bareRow G u).erase u).erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  let W := (H \ bareRow G u).erase u
  have hw : w ∈ W := hSub hwT
  have hq : q ∈ W := hSub hqT
  have hqw : q ≠ w := by intro he; subst q; omega
  obtain ⟨ J, hJ, hLocal, hJ11, hJ6, huJ, hKeep, hRet, hTotal, hAll, hProfile ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_a_eleven_exact_profile c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hw hw9 hw7 hs hws hq hq10 hq5
  have hAllA : ∀ x ∈ W.erase q, bareDegree G x = 9 ∧ spokes G H x = 7 := by
    intro x hx
    have hxq := ne_of_mem_erase hx
    have hxW := mem_of_mem_erase hx
    by_cases hxw : x = w
    · subst x
      exact ⟨ hw9, hw7 ⟩
    · have hxJ : x ∈ J := hAll (mem_erase.mpr ⟨ hxw, hxW ⟩)
      have hxH := (mem_sdiff.mp (mem_of_mem_erase hxW)).1
      exact hProfile x (mem_erase.mpr ⟨ hxq, mem_inter.mpr ⟨ hxJ, hxH ⟩ ⟩)
  have hPairCard : ((T.erase q).erase w).card = 1 := by
    have hwq : w ∈ T.erase q := mem_erase.mpr ⟨ Ne.symm hqw, hwT ⟩
    rw [card_erase_of_mem hwq, card_erase_of_mem hqT, hT3]
  obtain ⟨ x, hx ⟩ := card_pos.mp (by omega : 0 < ((T.erase q).erase w).card)
  have hxw : x ≠ w := ne_of_mem_erase hx
  have hxq : x ≠ q := ne_of_mem_erase (mem_of_mem_erase hx)
  have hxT : x ∈ T := mem_of_mem_erase (mem_of_mem_erase hx)
  have hxW : x ∈ W := hSub hxT
  have hxA := hAllA x (mem_erase.mpr ⟨ hxq, hxW ⟩)
  obtain ⟨ t, ht, hxt ⟩ := rank_twelve_eleven_three_external_triple_nine_seven_has_old_neighbor
    c hH hAlpha hSpokes huH hu11 hu3 hUnique hT3 hIndT hSub hxT hxA.1 hxA.2
  obtain ⟨ K, hK, hKLocal, hK11, hK6, huK, hKKeep, hKRet, hKTotal, hKAll ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_a_eleven_all_external c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hxW hxA.1 hxA.2 ht hxt hq hq10 hq5
  have hWind : G.IsIndepSet W := by
    intro a ha b hb hab habAdj
    by_cases haw : a = w
    · subst a
      by_cases hbx : b = x
      · subst b
        exact hIndT hwT hxT (Ne.symm hxw) habAdj
      · have hwK : w ∈ K := hKAll (mem_erase.mpr ⟨ Ne.symm hxw, hw ⟩)
        have hbK : b ∈ K := hKAll (mem_erase.mpr ⟨ hbx, hb ⟩)
        exact hK hwK hbK hab habAdj
    · by_cases hbw : b = w
      · subst b
        by_cases hax : a = x
        · subst a
          exact hIndT hxT hwT hxw habAdj
        · have haK : a ∈ K := hKAll (mem_erase.mpr ⟨ hax, ha ⟩)
          have hwK : w ∈ K := hKAll (mem_erase.mpr ⟨ Ne.symm hxw, hw ⟩)
          exact hK haK hwK hab habAdj
      · exact hJ (hAll (mem_erase.mpr ⟨ haw, ha ⟩)) (hAll (mem_erase.mpr ⟨ hbw, hb ⟩)) hab habAdj
  exact ⟨ hWind, hAllA ⟩

#print axioms rank_twelve_eleven_three_unique_hub_external_a_quartet
end Erdos151.Order67
