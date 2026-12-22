import Order67ThirteenHighTwelveNoEightThreePSevenHighSuccessor

/-! A seven-high P probe cannot select another P anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_three_p_seven_high_no_other_p
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {v d q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hTind : G.IsIndepSet T) (hT4 : T.card = 4)
    (hdT : d ∈ T) (hqT : q ∈ T) (hqNe : q ≠ d)
    (hTypes : ∀ z ∈ T, z ≠ d → bareDegree G z = 10 ∧ spokes G H z = 5)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hWidth : (I ∩ H).card = 7) (hRet : 4 ≤ bareContacts G (I \ H) v) : q ∉ I := by
  intro hqI
  let S := I ∩ H
  let U := H \ T
  let Q := I ∩ T
  let W := I ∩ U
  have hqType := hTypes q hqT hqNe
  have hqH := hTH hqT
  have hqS : q ∈ S := mem_inter.mpr ⟨ hqI, hqH ⟩
  have hDelta := rank_twelve_eleven_retaining_four_deficit_le_three c hH hAlpha hSpokes hvH hI hI11 hRet
  change (∑ z ∈ S, (7 - spokes G H z)) ≤ 3 at hDelta
  have hQsub : Q ⊆ ({q,d} : Finset (Fin 67)) := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzT := (mem_inter.mp hz).2
    by_cases hzq : z = q
    . simp [hzq]
    . by_cases hzd : z = d
      . simp [hzd]
      . have hzType := hTypes z hzT hzd
        have hzS : z ∈ S := mem_inter.mpr ⟨ hzI, hTH hzT ⟩
        have hPairSub : ({q,z} : Finset (Fin 67)) ⊆ S := by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl
          . exact hqS
          . exact hzS
        have hPair := sum_le_sum_of_subset_of_nonneg (s := ({q,z} : Finset (Fin 67))) (t := S)
          (f := fun t => 7 - spokes G H t) hPairSub (by intros; omega)
        simp [Ne.symm hzq] at hPair
        omega
  have hQ2 : Q.card ≤ 2 := by
    have hc := card_le_card hQsub
    have hPairCard : ({q,d} : Finset (Fin 67)).card = 2 := by simp [hqNe]
    omega
  have hU9 : U.card = 9 := by
    change (H \ T).card = 9
    rw [card_sdiff_of_subset hTH, hH, hT4]
  have hRow : bareContacts G U q = 5 := by
    have he : U.filter (Bare G q) = bareRow G q ∩ H := by
      ext z
      simp only [U, mem_filter, mem_sdiff, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hz; exact ⟨ hz.2, hz.1.1 ⟩
      . intro hz
        have hzT : z ∉ T := by
          intro hzT
          exact (hTind hqT hzT hz.1.1.ne) hz.1.1
        exact ⟨ ⟨ hz.2, hzT ⟩, hz.1 ⟩
    have hc := (bare_row_cut (G := G) (H := H) q).1
    unfold bareContacts
    rw [he]
    omega
  have hRowO : U.filter (Bare G q) ⊆ U \ I := by
    intro z hz
    have hzU := (mem_filter.mp hz).1
    have hqz := (mem_filter.mp hz).2
    have hzI : z ∉ I := by
      intro hzI
      exact (hI hqI hzI hqz.1.ne) hqz.1
    exact mem_sdiff.mpr ⟨ hzU, hzI ⟩
  have hO5 := card_le_card hRowO
  change bareContacts G U q ≤ (U \ I).card at hO5
  have hUcut := card_sdiff_add_card_inter U I
  have hW4 : W.card ≤ 4 := by
    have he : U ∩ I = W := inter_comm U I
    rw [he] at hUcut
    omega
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
  omega

#print axioms rank_twelve_three_p_seven_high_no_other_p
end Erdos151.Order67
