import Order67ThirteenHighTwelveNoEightNoTenOneLowerMaximum
import Order67ThirteenHighThirteenQEmpty

/-! Complementary A terminals at four (9,6) highs contradict the low-incidence budget. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ThirteenHighThirteen (bareContacts_union_disjoint)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_complementary_terminals_impossible
    {G : SimpleGraph (Fin 67)} {H I J : Finset (Fin 67)} {a b u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (hbH : b ∈ H)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9)
    (hI : G.IsIndepSet I) (hIlocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (hIwidth : (I ∩ H).card = 6)
    (hIret : 5 ≤ bareContacts G (I \ H) a) (hItotal : 7 ≤ bareContacts G I a)
    (hJ : G.IsIndepSet J) (hJlocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hJwidth : (J ∩ H).card = 6)
    (hJret : 5 ≤ bareContacts G (J \ H) b) (hJtotal : 7 ≤ bareContacts G J b)
    (hDisj : Disjoint (I ∩ H) (J ∩ H)) (hUnion : (I ∩ H) ∪ (J ∩ H) = H.erase u) : False := by
  let P := H.erase u
  let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
  have hLowTwo {K : Finset (Fin 67)} {v : Fin 67}
      (hvH : v ∈ H) (hK : G.IsIndepSet K) (hKL : OrdinaryLocal G K)
      (hK11 : K.card = 11) (hK6 : (K ∩ H).card = 6)
      (hRet : 5 ≤ bareContacts G (K \ H) v) (hTotal : 7 ≤ bareContacts G K v) :
      ∀ l ∈ lows H, bareContacts G (K ∩ H) l ≤ 2 := by
    intro l hl
    have hlH : l ∉ H := (mem_sdiff.mp hl).2
    by_cases hlK : l ∈ K
    · have he : (K ∩ H).filter (Bare G l) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro x hx hlx
        exact hK hlK (mem_inter.mp hx).1 hlx.1.ne hlx.1
      change ((K ∩ H).filter (Bare G l)).card ≤ 2
      rw [he, card_empty]
      decide
    · have hc := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha hvH
        hK hKL hK11 hK6 hRet hTotal (fun z hz => hB z (mem_inter.mp hz).2)
        hlK (fun he => hlH (he ▸ hvH))
      exact (card_le_card (filter_subset_filter (Bare G l) (inter_subset_left : K ∩ H ⊆ K))).trans hc
  have hFour (l : Fin 67) (hl : l ∈ lows H) : bareContacts G P l ≤ 4 := by
    have hLeft := hLowTwo haH hI hIlocal hI11 hIwidth hIret hItotal l hl
    have hRight := hLowTwo hbH hJ hJlocal hJ11 hJwidth hJret hJtotal l hl
    have he := bareContacts_union_disjoint (G := G) hDisj l
    rw [hUnion] at he
    change bareContacts G P l ≤ 4
    change bareContacts G P l = _ at he
    omega
  obtain ⟨K, hMax⟩ := G.exists_isNIndepSet_indepNum
  have hK12 := hMax.card_eq.trans hAlpha
  obtain ⟨_, hK6, hZero, hMGe⟩ := rank_twelve_no_eight_no_ten_one_lower_maximum ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly hMax.isIndepSet hK12
  let M := H.filter (Bare G u)
  have hMP : M ⊆ P := by
    intro v hv
    obtain ⟨hvH, huv⟩ := mem_filter.mp hv
    exact mem_erase.mpr ⟨huv.1.ne.symm, hvH⟩
  have hSelectedM {Q : Finset (Fin 67)} {v : Fin 67}
      (hvH : v ∈ H) (hQ : G.IsIndepSet Q) (hQ11 : Q.card = 11)
      (hRet : 5 ≤ bareContacts G (Q \ H) v) : ((Q ∩ H) ∩ M).card ≤ 2 := by
    have hD := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp hvH hQ hQ11 hRet
    have hLower : ((Q ∩ H) ∩ M).card ≤ ∑ x ∈ (Q ∩ H) ∩ M, (7 - spokes G H x) := by
      simpa using (sum_le_sum (s := (Q ∩ H) ∩ M) (f := fun _ => (1 : ℕ))
        (g := fun x => 7 - spokes G H x) (fun x hx => by
          obtain ⟨hxH, hux⟩ := mem_filter.mp (mem_inter.mp hx).2
          have hx9 := hOnly x hxH hux.1.ne.symm
          have hs := hSp x hxH
          by_contra! hn
          have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
            hxH hx9 (by omega) huH (flipBare hux)
          omega))
    have hLe := sum_le_sum_of_subset_of_nonneg (f := fun x => 7 - spokes G H x)
      (inter_subset_left : (Q ∩ H) ∩ M ⊆ Q ∩ H) (fun _ _ _ => Nat.zero_le _)
    omega
  have hCover : M ⊆ ((I ∩ H) ∩ M) ∪ ((J ∩ H) ∩ M) := by
    intro x hx
    have hIn : x ∈ (I ∩ H) ∪ (J ∩ H) := hUnion.symm ▸ hMP hx
    exact (mem_union.mp hIn).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h, hx⟩))
      (fun h => mem_union_right _ (mem_inter.mpr ⟨h, hx⟩))
  have hM4 : M.card = 4 := by
    have hc := (card_le_card hCover).trans (card_union_le _ _)
    have hmi := hSelectedM haH hI hI11 hIret
    have hmj := hSelectedM hbH hJ hJ11 hJret
    change 4 ≤ M.card at hMGe
    omega
  have hL6 : (K \ H).card = 6 := by have he := card_sdiff_add_card_inter K H; omega
  have hCap := thirteen_high_relative_exclusive_incidence_of_contact_cap (G := G) (P := P) hH 4
    (show K \ H ⊆ lows H from fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩)
    hZero (fun l hl => hFour l (mem_sdiff.mp hl).1)
  obtain ⟨hASum, hSpCount, _⟩ :=
    rank_twelve_no_eight_no_ten_one_lower_spoke_sets ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
  change A.card + M.card = 12 at hASum
  change (∑ v ∈ P, spokes G H v) + M.card = 84 at hSpCount
  have hEx := rank_twelve_no_eight_no_ten_one_lower_exclusive_count ctx hH hAlpha hSp hB huH hu8
  change 5 * A.card ≤ ((lows H).filter (fun l => bareContacts G P l = 1)).card at hEx
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_complementary_terminals_impossible
end Erdos151.Order67
