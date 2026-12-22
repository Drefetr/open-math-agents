import Order67PEmptySixIsolatedCrossing
import Order67PEmptyIsolatedFinish

/-! Near-hub exclusion and domination in the six-hub isolated grade-nine branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_isolated_near_terminal
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 16 ≤ 2 * I.card)
    (hRetained : 16 ≤ I.card + bareContacts G (I \ H) u) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 8 ∧ (J ∩ U).card = 5 ∧
      (J ∩ H).card + 2 * I.card ≤ (I ∩ H).card + 2 * J.card ∧
      bareContacts G (J \ H) u = 4 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 3 ∧ (∑ x ∈ J, bareDegree G x) ≥ 86 ∧
      OrdinaryEnlargementChain G I J (12 - I.card) := by
  intro U
  obtain ⟨J,m,hJ,hLocal,hOrd⟩ := exists_ordinary_local_after_adjacency_enlargements hI
  have hChain := hOrd.toEnlargementChain
  obtain ⟨hJSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hJWidth := enlargement_chain_high_count (H := H) hChain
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
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let X := H \ U
  let s := (J ∩ X).card
  let S := J ∩ H
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let C := ∑ y ∈ X \ J, min (bareContacts G S y) 2
  obtain ⟨hCap,hCross⟩ := noP_six_isolated_marked_crossing_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hCount hIso hGrade hJ hu hu8 huJ
  change effective G J + bareContacts G (J \ H) u + s + δ ≤ 5 * J.card + 3 * S.card + 2 + C at hCap
  change C ≤ min ((7 - s) * min 2 s) (s + 2 * δ) at hCross
  have hUH : U ⊆ H := filter_subset _ _
  have hs : s ≤ 7 := by
    have hX : X.card = 7 := by
      change (H \ U).card = 7
      rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
    exact (card_le_card inter_subset_right).trans_eq hX
  have hO := hCross.trans (min_le_left _ _)
  have hS := hCross.trans (min_le_right _ _)
  have hGain := six_isolated_crossing_gain_bound hs hO hS
  have hK : (J ∩ U).card ≤ 5 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),show U.card = 6 from hCount] at hh
    exact hh
  have hParts : s + (J ∩ U).card = S.card := by
    have hPart := card_sdiff_add_card_inter S U
    have hEq : S \ U = J ∩ X := by ext x; simp [S,X,and_assoc]
    have hInter : S ∩ U = J ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    rw [hEq,hInter] at hPart
    exact hPart
  change S.card + ((I ∩ H) \ J).card ≤ (I ∩ H).card + 2 * m at hJWidth
  have hWidth' : S.card + 2 * I.card ≤ (I ∩ H).card + 2 * J.card := by omega
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  have hRaw := isolated_raw_with_selected_U_discount (I := J) hLow hGrade hIso
  change (∑ x ∈ J, bareDegree G x) + (J ∩ U).card ≤ 5 * J.card + 4 * S.card at hRaw
  have hEx := TwelveHighUpper.effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have ht6 : S.card = 6 := by omega
    by_cases hk3 : (J ∩ U).card ≤ 3
    · have hGain' := six_isolated_crossing_gain_bound_of_three hs (by omega : 3 ≤ s) hO hS
      omega
    · omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have ht : S.card = 8 := by omega
    have hS3 : 3 ≤ s := by omega
    have he : s = 3 := by
      by_contra! hne
      have hGain' := six_isolated_crossing_gain_bound_of_four hs (by omega : 4 ≤ s) hO hS
      omega
    have hGain' := six_isolated_crossing_gain_bound_of_three hs hS3 hO hS
    rw [he] at hO
    norm_num at hO
    have hd : δ ≤ 3 := by omega
    have hm3 : m = 12 - I.card := by omega
    exact ⟨J,hJ,hLocal,huJ,h,ht,by omega,hWidth',by omega,hd,by omega,hm3 ▸ hOrd⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    by_cases ht : S.card ≤ 8
    · omega
    by_cases h9 : S.card = 9
    · have hGain' := six_isolated_crossing_gain_bound_of_four hs (by omega : 4 ≤ s) hO hS
      omega
    · have h5 : 5 ≤ s := by omega
      have hC4 : C ≤ 4 := by interval_cases s <;> norm_num at hO <;> omega
      omega

#print axioms noP_six_isolated_near_terminal


open Classical in
theorem noP_six_isolated_low_eight_meets_high
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hGrade : ∀ x, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (hv : v ∈ H)
    (hI : G.IsIndepSet I) (hI8 : I.card = 8) (hIL : ∀ x ∈ I, x ∉ H)
    (hRetained : 7 ≤ bareContacts G I u) : ∃ x ∈ I, G.Adj v x := by
  by_contra! hMiss
  let K := insert v I
  have hvI : v ∉ I := fun he => hIL v he hv
  have hK : G.IsIndepSet K := indep_insert_of_misses hI hMiss
  have hK9 : K.card = 9 := by change (insert v I).card = 9; rw [card_insert_of_notMem hvI,hI8]
  have hWidth : (K ∩ H).card ≤ 1 := by
    have hSub : K ∩ H ⊆ {v} := fun x hx => by
      obtain ⟨hxK,hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp hxK with he | he
      · exact mem_singleton.mpr he
      · exact False.elim (hIL x he hxH)
    have hLe := card_le_card hSub
    simpa using hLe
  have hSub : I ⊆ K \ H := fun x hx => mem_sdiff.mpr ⟨mem_insert_of_mem hx,hIL x hx⟩
  have hMono : bareContacts G I u ≤ bareContacts G (K \ H) u :=
    card_le_card (filter_subset_filter _ hSub)
  obtain ⟨J,_,_,_,h12,h8,_,hGain,_,_,_,_⟩ :=
    noP_six_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
      hGrade hu hu8 hK (by omega) (by omega) (by omega)
  omega

#print axioms noP_six_isolated_low_eight_meets_high
end Erdos151.Order67.ThirteenHighThirteen
