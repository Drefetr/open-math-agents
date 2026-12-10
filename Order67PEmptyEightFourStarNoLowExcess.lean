import Order67PEmptyEightFourStarRaw

/-! The grade-ten four-star terminal spends its full slack outside the marked root. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem four_star_grade_ten_terminal_zero_remaining_excess
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun x => spokes G H x = 8).card = 8)
    {u v r : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hvU : bareContacts G (H.filter fun x => spokes G H x = 8) v = 2)
    (hr : r ∈ H) (hr8 : spokes G H r ≠ 8)
    (hrU : bareContacts G (H.filter fun x => spokes G H x = 8) r = 0)
    (hrv : r ≠ v) (hDegree : bareDegree G v = 10) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧
      (J ∩ H.filter (fun x => spokes G H x = 8)).card = 6 ∧
      bareContacts G (J \ H) u = 5 ∧
      spokes G H v = 6 ∧
      bareRemainingExcess G H J u = 0 := by
  let U : Finset (Fin 67) := H.filter (fun x => spokes G H x = 8)
  obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,ht,hRet,hSlack,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  let S : Finset (Fin 67) := J ∩ H
  let K : Finset (Fin 67) := J ∩ U
  have hSsub : K ⊆ S := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
  have hvNotU : v ∉ U := fun hh => hv8 (mem_filter.mp hh).2
  have hvNotK : v ∉ K := fun hh => hvNotU (mem_inter.mp hh).2
  have hDeltaLower : 1 ≤ ∑ x ∈ S, (7 - spokes G H x) := by
    have hSingle := single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hvS
    have hMixedCaps := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes
      hAlpha hP hCount hu hu8 hv hv8 huv.1
    have hvSpokeLe : spokes G H v ≤ 6 := by
      by_contra! h
      have hv9 := hMixedCaps.2 v hv h
      omega
    exact (show 1 ≤ 7 - spokes G H v by omega).trans hSingle
  have hKcard : K.card = 6 := by
    rcases hCases with hFive | hSix
    · rcases hFive with ⟨hk5,hZ⟩
      have hSlack' := hSlack
      change (∑ x ∈ S, (7 - spokes G H x)) + _ + _ + 10 ≤ 2 * K.card at hSlack'
      rw [hk5] at hSlack'
      omega
    · exact hSix.1
  have hRestCard : (S \ K).card = 1 := by
    have hpart := card_sdiff_add_card_inter S K
    rw [inter_eq_right.mpr hSsub,ht,hKcard] at hpart
    omega
  have hRestEq : S \ K = {v} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      by_contra hxv
      have hPair : ({v,x} : Finset (Fin 67)) ⊆ S \ K := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl | rfl
        · exact mem_sdiff.mpr ⟨hvS,hvNotK⟩
        · exact hx
      have hle := card_le_card hPair
      have hxne : x ≠ v := by
        intro e
        apply hxv
        simp [e]
      rw [card_pair hxne.symm] at hle
      omega
    · rw [card_singleton,hRestCard]
  have hrNotU : r ∉ U := fun hh => hr8 (mem_filter.mp hh).2
  have hrS : r ∉ S := by
    intro hrS
    have hrK : r ∉ K := fun hk => hrNotU (mem_inter.mp hk).2
    have hrRest : r ∈ S \ K := mem_sdiff.mpr ⟨hrS,hrK⟩
    rw [hRestEq] at hrRest
    have hrEq : r = v := by simpa only [Finset.mem_singleton] using hrRest
    exact hrv hrEq
  have hrJ : r ∉ J := fun hj => hrS (mem_inter.mpr ⟨hj,hr⟩)
  have hRshort : 1 ≤ 2 - bareContacts G S r - (if r ∈ U then 1 else 0) := by
    have hrPart := bareContacts_partition (G := G) (I := S) (H := K) r
    have hKzero : bareContacts G K r = 0 := by
      have hSub : K ⊆ U := inter_subset_right
      have hmono := card_le_card (filter_subset_filter (Bare G r) hSub)
      change bareContacts G K r ≤ bareContacts G U r at hmono
      change bareContacts G U r = 0 at hrU
      rw [hrU] at hmono
      exact Nat.eq_zero_of_le_zero hmono
    rw [inter_eq_right.mpr hSsub, hRestEq, hKzero] at hrPart
    have hSingleton : bareContacts G ({v} : Finset (Fin 67)) r ≤ 1 := by
      unfold bareContacts
      exact (card_le_card (filter_subset _ _)).trans (by simp)
    have hSr : bareContacts G S r ≤ 1 := by omega
    rw [if_neg hrNotU]
    omega
  have hrOmitted : r ∈ (H \ J).erase u := by
    apply mem_erase.mpr
    refine ⟨?_,mem_sdiff.mpr ⟨hr,hrJ⟩⟩
    intro hru
    subst r
    exact hr8 hu8
  have hShortSum : 1 ≤ ∑ y ∈ (H \ J).erase u,
      (2 - bareContacts G S y - (if y ∈ U then 1 else 0)) :=
    hRshort.trans (single_le_sum (f := fun y =>
      2 - bareContacts G S y - (if y ∈ U then 1 else 0))
      (fun _ _ => Nat.zero_le _) hrOmitted)
  have hSlack' := hSlack
  change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u,
        (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * K.card at hSlack'
  rw [hKcard] at hSlack'
  have hDelta : ∑ x ∈ S, (7 - spokes G H x) = 1 := by omega
  have hRem : bareRemainingExcess G H J u = 0 := by omega
  have hKzero : ∑ x ∈ K, (7 - spokes G H x) = 0 := by
    apply sum_eq_zero
    intro x hx
    exact Nat.sub_eq_zero_of_le (by rw [(mem_filter.mp (mem_inter.mp hx).2).2]; omega)
  have hSplit := sum_sdiff (f := fun x => 7 - spokes G H x) hSsub
  rw [hRestEq] at hSplit
  rw [hKzero] at hSplit
  have hvDef : 7 - spokes G H v = 1 := by
    simpa using hSplit.trans hDelta
  have hvSpokes : spokes G H v = 6 := by omega
  exact ⟨J,hJ,hLocal,hvJ,huJ,h12,ht,hKcard,hRet,hvSpokes,hRem⟩

end Erdos151.Order67.ThirteenHighThirteen
