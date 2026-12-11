import Order67ThirteenHighTwelveEightTenOutsideSum
import Order67ThirteenHighTwelveSevenElevenImpossible

/-! A nonempty eight-spoke ten family has at most nine highs at independence twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

open Classical in
theorem rank_twelve_eight_ten_count_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    (eightTenHighs G H).card ≤ 9 := by
  let P := eightTenHighs G H
  let F := P.biUnion (exclusiveLows G H)
  have hPH : P ⊆ H := filter_subset _ _
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hSupply := rank_twelve_eight_ten_family_supply ctx hH hAlpha hNoQ
  change 4 * P.card + (∑ v ∈ P, bareContacts G (H \ P) v) ≤ F.card at hSupply
  have hProbe (v : Fin 67) (hv : v ∈ P) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
        bareRow G v ∩ H ⊆ J ∧ 6 ≤ bareContacts G (J \ H) v ∧
        6 ≤ (J ∩ P).card + spokeDeficit G H J ∧ F.card ≤ 33 + 2 * (J ∩ P).card := by
    obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp hv
    obtain ⟨J,hJ,h12,h6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
    obtain ⟨_,hSel,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ h12 h6 hRet.ge hTot
    exact ⟨J,hJ,h12,h6,hKeep,hRet.ge,hSel,rank_twelve_eight_ten_family_coverage ctx hJ h12 h6⟩
  have hAll {J : Finset (Fin 67)} (h6 : (J ∩ H).card = 6) (hP6 : 6 ≤ (J ∩ P).card) :
      J ∩ H = J ∩ P := by
    have hs : J ∩ P ⊆ J ∩ H := fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hPH (mem_inter.mp hx).2⟩
    exact (eq_of_subset_of_card_le hs (by rw [h6]; exact hP6)).symm
  have hZero {J : Finset (Fin 67)} (he : J ∩ H = J ∩ P) : spokeDeficit G H J = 0 := by
    unfold spokeDeficit
    rw [he]
    exact sum_eq_zero fun x hx => by simp only [(mem_filter.mp (mem_inter.mp hx).2).2.1, Nat.sub_self]
  by_contra! hMany
  change 9 < P.card at hMany
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < P.card by omega)
  obtain ⟨J,hJ,hJ12,hJ6,_,_,_,hCap⟩ := hProbe p hp
  have hSel : (J ∩ P).card ≤ 6 := by
    have hc := card_le_card (show J ∩ P ⊆ J ∩ H from
      fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hPH (mem_inter.mp hx).2⟩)
    omega
  have hF45 : F.card ≤ 45 := by omega
  have hP11 : P.card ≤ 11 := by omega
  have hF43 : F.card ≤ 43 := by
    by_contra! hF
    have hOut (v : Fin 67) (hv : v ∈ P) : bareContacts G (H \ P) v = 0 := by
      obtain ⟨K,_,_,hK6,hKeep,_,_,hKCap⟩ := hProbe v hv
      have hk := hAll hK6 (by omega)
      have hd := hZero hk
      have hc := rank_twelve_eight_ten_terminal_outside_bound hKeep hK6 (by
        change 6 ≤ (K ∩ P).card + spokeDeficit G H K
        rw [← hk,hK6,hd])
      change bareContacts G (H \ P) v ≤ spokeDeficit G H K at hc
      rw [hd] at hc
      omega
    have hJall := hAll hJ6 (by omega)
    let S := J ∩ P
    have hS6 : S.card = 6 := by change (J ∩ P).card = 6; rwa [← hJall]
    have hSP : S ⊆ P := inter_subset_right
    have hSI : G.IsIndepSet S := hJ.mono (coe_subset.mpr inter_subset_left)
    have hBudget := rank_twelve_eight_ten_support_outside_sum hSP hSI
    change 2 * S.card ≤ 2 * (P.card - S.card) + (∑ x ∈ S, bareContacts G (H \ P) x) at hBudget
    rw [hS6,sum_eq_zero (fun x hx => hOut x (hSP hx))] at hBudget
    omega
  have hP10 : P.card = 10 := by omega
  have hZeroProbe : ∃ v ∈ P, ∃ K : Finset (Fin 67), G.IsIndepSet K ∧ (K ∩ H).card = 6 ∧
      6 ≤ (K ∩ P).card + spokeDeficit G H K ∧ spokeDeficit G H K = 0 := by
    by_contra h
    have hFive (v : Fin 67) (hv : v ∈ P) : 5 ≤ (exclusiveLows G H v).card := by
      obtain ⟨K,hK,hK12,hK6,_,hRet,hSel,_⟩ := hProbe v hv
      have hPos : spokeDeficit G H K ≠ 0 := fun he => h ⟨v,hv,K,hK,hK6,hSel,he⟩
      have he := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha (hPH hv) hK hK12 hK6 hRet
      omega
    have hDisj : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
      intro x hx y hy hne
      exact Finset.disjoint_left.mpr fun l hlx hly =>
        hne.symm ((mem_filter.mp hlx).2.2 y (hPH hy) (mem_filter.mp hly).2.1)
    have hSum := sum_le_sum (s := P) (f := fun _ => (5 : ℕ)) (g := fun v => (exclusiveLows G H v).card) hFive
    rw [sum_const,smul_eq_mul,← card_biUnion hDisj,hP10] at hSum
    change 10 * 5 ≤ F.card at hSum
    omega
  obtain ⟨v,hv,K,hK,hK6,hKSel,hKZero⟩ := hZeroProbe
  have hKall := hAll hK6 (by omega)
  let S := K ∩ P
  have hS6 : S.card = 6 := by change (K ∩ P).card = 6; rwa [← hKall]
  have hSP : S ⊆ P := inter_subset_right
  have hSI : G.IsIndepSet S := hK.mono (coe_subset.mpr inter_subset_left)
  have hBudget := rank_twelve_eight_ten_support_outside_sum hSP hSI
  change 2 * S.card ≤ 2 * (P.card - S.card) + (∑ x ∈ S, bareContacts G (H \ P) x) at hBudget
  rw [hS6,hP10] at hBudget
  have hIncl := sum_le_sum_of_subset_of_nonneg (f := bareContacts G (H \ P)) hSP
    (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms rank_twelve_eight_ten_count_le_nine
end Erdos151.Order67
