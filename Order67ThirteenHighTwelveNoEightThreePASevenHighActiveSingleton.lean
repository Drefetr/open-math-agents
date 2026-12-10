import Order67ThirteenHighTwelveNoEightThreePAElevenNoSingletonOmitted

/-! Each seven-high P probe uses the singleton with a positive internal edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_a_seven_high_forces_active_singleton
    {G : SimpleGraph (Fin 67)} {H T J : Finset (Fin 67)} {a p w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (hpT : p ∈ T) (hpJ : p ∉ J)
    (hwU : w ∈ H \ T) (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haFew : bareContacts G (H \ T) a ≤ 2)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hRet : 4 ≤ bareContacts G (J \ H) p) (hWidth : (J ∩ H).card = 7)
    (hSelected : J ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hGrade : ∀ z ∈ J ∩ (H \ T), bareDegree G z ≤ 9) :
    w ∈ J ∧ 1 ≤ bareContacts G (H \ T) w := by
  by_contra hn
  let U := H \ T
  let O := U \ J
  let S := J ∩ H
  let W := J ∩ U
  let Q := J ∩ T
  change ¬ (w ∈ J ∧ 1 ≤ bareContacts G U w) at hn
  push_neg at hn
  have hCost : ∀ z ∈ J ∩ U, bareContacts G U z ≤ 7 - spokes G H z := by
    intro z hz
    have hzJ := (mem_inter.mp hz).1
    have hzU := (mem_inter.mp hz).2
    have hzH := (mem_sdiff.mp hzU).1
    have hg := hGrade z hz
    have hs := hSpokes z hzH
    by_cases he : z = w
    . subst z
      have hh := hn hzJ
      have hz0 : bareContacts G U w = 0 := by omega
      omega
    . have hPart := bareContacts_partition (G := G) (I := H) (H := T) z
      rw [inter_eq_right.mpr hTH] at hPart
      change bareContacts G U z + bareContacts G T z = bareContacts G H z at hPart
      have hc := hCross z hzU he
      have hCut := (bare_row_cut (G := G) (H := H) z).1
      have hHigh : bareContacts G H z = (bareRow G z ∩ H).card := by
        unfold bareContacts bareRow
        congr 1
        ext q
        simp only [mem_filter, mem_inter, mem_univ, true_and]
        tauto
      omega
  have hO := rank_twelve_three_p_a_eleven_omitted_sharp_no_singleton_supply c hH hAlpha hSpokes
    hTH hpT hpJ haFew hJ hLocal hJ11 hRet hSelected hCost
  change O.card ≤ if a ∈ J then 2 else 1 at hO
  have hU9 : U.card = 9 := by
    change (H \ T).card = 9
    rw [card_sdiff_of_subset hTH, hH, hT4]
  have hUcut := card_sdiff_add_card_inter U J
  change O.card + (U ∩ J).card = U.card at hUcut
  have hUW : U ∩ J = W := inter_comm U J
  rw [hUW] at hUcut
  have hSdiff : S \ T = W := by ext z; simp [S, W, U, and_assoc, and_left_comm, and_comm]
  have hSinter : S ∩ T = Q := by
    ext z
    simp only [S, Q, mem_inter]
    constructor
    . intro hz; exact ⟨ hz.1.1, hz.2 ⟩
    . intro hz; exact ⟨ ⟨ hz.1, hTH hz.2 ⟩, hz.2 ⟩
  have hScut := card_sdiff_add_card_inter S T
  rw [hSdiff, hSinter] at hScut
  change S.card = 7 at hWidth
  by_cases haJ : a ∈ J
  . have haQ : a ∈ Q := mem_inter.mpr ⟨ haJ, haT ⟩
    have hQone : Q = {a} := eq_of_subset_of_card_le hSelected (by simp; exact ⟨ a, haQ ⟩)
    have hQcard : Q.card = 1 := by simp [hQone]
    simp only [haJ, if_true] at hO
    omega
  . have hQempty : Q = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have hza := hSelected hz
      simp only [mem_singleton] at hza
      subst z
      exact haJ (mem_inter.mp hz).1
    have hQcard : Q.card = 0 := by simp [hQempty]
    simp only [haJ, if_false] at hO
    omega

#print axioms rank_twelve_three_p_a_seven_high_forces_active_singleton
end Erdos151.Order67
