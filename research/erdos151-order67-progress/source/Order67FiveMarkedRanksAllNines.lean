import Order67FiveMarkedRanksNineSevenPropagation
import Order67PEmptyFiveNineSevenPure
import Order67PEmptyIsolatedNearHolderCapacity
import Order67FiveMarkedRanksBudget

/-! The all-(9,7) nonhub profile fails the private-holder count. -/

namespace Erdos151.Order67.FiveMarkedRanks

open ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem five_isolated_no_nine_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {v : Fin 67} (hv : v ∈ H) (hv7 : spokes G H v = 7) (hv9 : bareDegree G v = 9) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hU5 : U.card = 5 := hCount
  have hX8 : X.card = 8 := by
    change (H \ U).card = 8
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU5]
  have hAll (x : Fin 67) (hx : x ∈ X) : bareDegree G x = 9 ∧ spokes G H x = 7 :=
    five_isolated_nine_seven_propagates hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hv hv7 hv9 x hx
  have hRow2 (x : Fin 67) (hx : x ∈ X) : bareContacts G X x = 2 := by
    obtain ⟨hx9,hx7⟩ := hAll x hx
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) x
    have hSub : H.filter (Bare G x) = X.filter (Bare G x) := by
      apply Subset.antisymm _ (filter_subset_filter _ sdiff_subset)
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      have hyU : y ∉ U := fun h => hIso y hyH (mem_filter.mp h).2 x (mem_sdiff.mp hx).1 hxy.1.symm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,hyU⟩,hxy⟩
    have hEq : bareContacts G H x = bareContacts G X x := congrArg card hSub
    omega
  have hIndWidth (J : Finset (Fin 67)) (hJ : G.IsIndepSet J) : (J ∩ X).card ≤ 4 := by
    let T := J ∩ X
    let O := X \ J
    have hCross (x : Fin 67) (hx : x ∈ T) : bareContacts G O x = 2 := by
      have he : O.filter (Bare G x) = X.filter (Bare G x) := by
        apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
        intro y hy
        obtain ⟨hyX,hxy⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyX,fun h => hJ (mem_inter.mp hx).1 h hxy.1.ne hxy.1⟩,hxy⟩
      change (O.filter (Bare G x)).card = 2
      rw [he]
      exact hRow2 x (mem_inter.mp hx).2
    have hCnt := sum_congr (s₁ := T) rfl hCross
    rw [sum_const,smul_eq_mul,sum_bareContacts_comm T O] at hCnt
    have hCap (x : Fin 67) (hx : x ∈ O) : bareContacts G T x ≤ 2 :=
      (card_le_card (filter_subset_filter _ inter_subset_right)).trans (hRow2 x (mem_sdiff.mp hx).1).le
    have hSum := sum_le_sum hCap
    rw [sum_const,smul_eq_mul,hCnt] at hSum
    have hPart := card_sdiff_add_card_inter X J
    rw [inter_comm X J,hX8] at hPart
    change O.card + T.card = 8 at hPart
    change T.card ≤ 4
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < U.card by omega)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  apply ThirteenHighThirteen.noP_near_holder_capacity_impossible hG hNo14 huH hu8
  intro I hI hn ht hr
  obtain ⟨J,m,hJ,hLocal,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let A := (I \ H).filter (Bare G u)
  have hAsub : A ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hKeep : 16 ≤ J.card + bareContacts G (J \ H) u := by
    have hALost := (card_le_card (sdiff_subset_sdiff_left J hAsub)).trans hLost
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨hxA,hxJ⟩ := mem_inter.mp hx
      obtain ⟨hxIL,hux⟩ := mem_filter.mp hxA
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxIL).2⟩,hux⟩
    have hLe : (A ∩ J).card ≤ bareContacts G (J \ H) u := card_le_card hSub
    have hAcard : A.card = bareContacts G (I \ H) u := rfl
    omega
  have hTop := hJ.card_le_indepNum.trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)

  let S := J ∩ H
  let k := (J ∩ U).card
  let s := (J ∩ X).card
  have hs4 : s ≤ 4 := hIndWidth J hJ
  have hPart : S.card = k + s := by
    have hCut := card_sdiff_add_card_inter S U
    have hEq : S ∩ U = J ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(mem_filter.mp h.2).1⟩,h.2⟩⟩
    have hDiff : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    rw [hEq,hDiff,Nat.add_comm] at hCut
    exact hCut.symm
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hWidth
  change 9 ≤ I.card at hn
  have hKbound : k ≤ 4 := by
    have htU : J ∩ U ⊆ U.erase u := by
      intro x hx
      obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
      exact mem_erase.mpr ⟨fun h => huJ (h ▸ hxJ),hxU⟩
    have hh := card_le_card htU
    rw [card_erase_of_mem hu,hU5] at hh
    exact hh
  have hδ0 : (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨_,hxH⟩ := mem_inter.mp hx
    by_cases hxU : x ∈ U
    · simp [(mem_filter.mp hxU).2]
    · simp [(hAll x (mem_sdiff.mpr ⟨hxH,hxU⟩)).2]
  have hRaw := five_isolated_double_raw_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  rw [hδ0,add_zero] at hRaw
  change 2 * (∑ x ∈ J, bareDegree G x) + 2 * k ≤ 10 * J.card + 8 * S.card at hRaw
  have hCenter := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hCenter
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hCenter
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hTerminal : S.card + 16 = 2 * J.card := by
    have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
    rcases hRank with h | h | h | h | h
    · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
      omega
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
      omega
    · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
      omega
    · have hh := few_hubs_maximum_retains_at_most_one hG hNo14 hH hLow hSpokes hAlpha hP
        hCount.le hJ h huH huJ
      omega
  refine ⟨?_,?_⟩
  · omega
  intro x hx y hy hxy
  have hxH := (mem_inter.mp hx).2
  by_cases hxU : x ∈ U
  · exact eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP x hxH (mem_filter.mp hxU).2 y hy hxy
  obtain ⟨hx9,hx7⟩ := hAll x (mem_sdiff.mpr ⟨hxH,hxU⟩)
  have hGrade (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by
    by_cases hzU : z ∈ U
    · exact eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hz (mem_filter.mp hzU).2
    · exact (hAll z (mem_sdiff.mpr ⟨hz,hzU⟩)).1.le
  exact five_nine_seven_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount hGrade hxH hx7 hx9 y hxy

#print axioms five_isolated_no_nine_seven
end Erdos151.Order67.FiveMarkedRanks
