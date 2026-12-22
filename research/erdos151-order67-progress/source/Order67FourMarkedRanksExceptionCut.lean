import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksNearException
import Order67FourMarkedRanksNineSevenTerminal
import Order67PEmptyFourMaximum


/-! The crossing and raw equalities of the apparent isolated four-hub twelve profile. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_exception_cut
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : 9 ≤ J.card)
    (ht : (J ∩ H).card + 16 ≤ 2 * J.card)
    (hr : 16 ≤ J.card + bareContacts G (J \ H) u)
    {p q : Fin 67}
    (h12 : J.card = 12)
    (hp : p ∈ J ∩ (H \ H.filter fun a => spokes G H a = 8))
    (hq : q ∈ J ∩ (H \ H.filter fun a => spokes G H a = 8)) (hpq : p ≠ q)
    (hp7 : bareDegree G p = 7 ∧ spokes G H p = 7)
    (hq8 : bareDegree G q = 8 ∧ spokes G H q = 6)
    (hOther : ∀ a ∈ J ∩ (H \ H.filter fun a => spokes G H a = 8),
      a ≠ p → a ≠ q → bareDegree G a = 9 ∧ spokes G H a = 7) :
    let U := H.filter fun a => spokes G H a = 8
    let X := H \ U
    let T := J ∩ X
    (∀ a ∈ X \ J, bareContacts G T a = 2) ∧
    (∀ a ∈ T, a ≠ p → bareContacts G (X \ J) a = 2) ∧
    bareContacts G H p = 0 := by
  intro U X T
  let Y := X \ J
  let S := J ∩ H
  let k := (J ∩ U).card
  let B := ∑ a ∈ J, bareDegree G a
  let d := ∑ a ∈ S, (7 - spokes G H a)
  let r := bareContacts G (J \ H) u
  obtain ⟨hWidth,hCases⟩ :=
    four_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hu hu8 huJ hJ hLocal hn ht hr
  change S.card + 16 = 2 * J.card at hWidth
  change (J.card = 10 ∧ k = 1 ∧ d ≤ 4 ∧ 67 ≤ B) ∨
    (J.card = 11 ∧ ((k = 2 ∧ d ≤ 2) ∨ (k = 3 ∧ d ≤ 5)) ∧ 77 ≤ B) ∨
    (J.card = 12 ∧ k = 3 ∧ d ≤ 1 ∧ 86 ≤ B) at hCases
  have hk : k = 3 := by rcases hCases with h | h | h <;> omega
  have hd1 : d ≤ 1 := by rcases hCases with h | h | h <;> omega
  let b := bareDegree G
  have hSU : J ∩ U ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hST : S \ (J ∩ U) = T := by
    ext a
    simp only [S,T,X,U,mem_inter,mem_sdiff,mem_filter]
    tauto
  have hPart := card_sdiff_add_card_eq_card hSU
  rw [hST] at hPart
  change T.card + k = S.card at hPart
  have hLPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hLPart
  have hSb := sum_sdiff (f := b) hSU
  rw [hST] at hSb
  have hJb := sum_sdiff (f := b) (show S ⊆ J from inter_subset_left)
  change (∑ a ∈ J \ (J ∩ H), b a) + (∑ a ∈ S, b a) = B at hJb
  rw [sdiff_inter_self_left] at hJb
  have hLowB := sum_le_sum (s := J \ H) fun a ha => hLow a (mem_sdiff.mp ha).2
  rw [sum_const,smul_eq_mul] at hLowB
  change (∑ a ∈ J \ H, b a) ≤ _ at hLowB
  have hUB := sum_le_sum (s := J ∩ U) (f := b) (g := fun _ => 8) fun a ha => by
    have haU := (mem_inter.mp ha).2
    obtain ⟨haH,ha8⟩ := mem_filter.mp haU
    have hh := four_isolated_weighted_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH
    change 2 * bareDegree G a + (if a ∈ U then 2 else 0) ≤ 18 + (7 - spokes G H a) at hh
    change spokes G H a = 8 at ha8
    rw [if_pos haU,ha8] at hh
    change bareDegree G a ≤ 8
    omega
  rw [sum_const,smul_eq_mul] at hUB
  change (∑ a ∈ J ∩ U, b a) ≤ k * 8 at hUB
  have hRaw : B + 5 * T.card ≤ 5 * J.card + 3 * k + (∑ a ∈ T, b a) := by omega
  have hT5 : T.card = 5 := by omega
  let V := T \ {p,q}
  have hPair : ({p,q} : Finset (Fin 67)) ⊆ T := insert_subset hp (singleton_subset_iff.mpr hq)
  have hV3 : V.card = 3 := by
    have hh := card_sdiff_add_card_eq_card hPair
    rw [card_pair hpq,hT5] at hh
    change V.card + 2 = 5 at hh
    omega
  have hVsum : (∑ a ∈ V, b a) = 27 := by
    calc
      _ = ∑ _a ∈ V, 9 := sum_congr rfl fun a ha => by
        obtain ⟨haT,haPQ⟩ := mem_sdiff.mp ha
        exact (hOther a haT (fun h => haPQ (by simp [h])) (fun h => haPQ (by simp [h]))).1
      _ = _ := by simp [hV3]
  have hTb : (∑ a ∈ T, b a) = 42 := by
    have hh := sum_sdiff (f := b) hPair
    rw [sum_insert (by simp [hpq]),sum_singleton] at hh
    change (∑ a ∈ V,b a) + (b p + b q) = _ at hh
    have hpB : b p = 7 := hp7.1
    have hqB : b q = 8 := hq8.1
    omega
  have hB86 : B ≤ 86 := by omega
  have hp0 : bareContacts G H p = 0 := by
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) p
    obtain ⟨hpB,hpS⟩ := hp7
    omega
  have hd : d = 1 := by
    have hqS : q ∈ S := mem_inter.mpr ⟨(mem_inter.mp hq).1,(mem_sdiff.mp (mem_inter.mp hq).2).1⟩
    have hqD := single_le_sum (s := S) (f := fun a => 7 - spokes G H a) (fun _ _ => Nat.zero_le _) hqS
    change 7 - spokes G H q ≤ d at hqD
    have hqS6 := hq8.2
    omega
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
  change 16 ≤ J.card + r at hr
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hr4 : r = 4 := by omega
  let W := (H \ J).erase u
  let short (a : Fin 67) := 2 - bareContacts G S a - (if a ∈ U then 1 else 0)
  have hMark := marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ hu huJ hf
  change 84 + U.card + r + d + bareRemainingExcess G H J u + (∑ a ∈ W, short a) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * k at hMark
  rw [show U.card = 4 from hCount,if_pos hu8] at hMark
  refine ⟨?_,?_,hp0⟩
  · intro a ha
    obtain ⟨⟨haH,haU⟩,haJ⟩ := (mem_sdiff.mp ha).imp_left mem_sdiff.mp
    have hau : a ≠ u := fun h => haU (h ▸ mem_filter.mpr ⟨hu,hu8⟩)
    have haW : a ∈ W := mem_erase.mpr ⟨hau,mem_sdiff.mpr ⟨haH,haJ⟩⟩
    have hh := single_le_sum (s := W) (f := short) (fun _ _ => Nat.zero_le _) haW
    change 2 - bareContacts G S a - (if a ∈ U then 1 else 0) ≤ _ at hh
    rw [if_neg haU,tsub_zero] at hh
    have hFilt : S.filter (Bare G a) = T.filter (Bare G a) := by
      apply Subset.antisymm _ (filter_subset_filter _ (inter_subset_inter Subset.rfl sdiff_subset))
      intro z hz
      obtain ⟨⟨hzJ,hzH⟩,haz⟩ := (mem_filter.mp hz).imp_left mem_inter.mp
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hzJ,mem_sdiff.mpr ⟨hzH,fun hzU =>
        hIso z hzH (mem_filter.mp hzU).2 a haH haz.1.symm⟩⟩,haz⟩
    have he : bareContacts G S a = bareContacts G T a := congrArg card hFilt
    have hMono : bareContacts G S a ≤ bareContacts G J a :=
      card_le_card (filter_subset_filter _ inter_subset_left)
    have hrMono : r ≤ bareContacts G J u := card_le_card (filter_subset_filter _ sdiff_subset)
    have hTwo := effective_sum_add_two_excess_le_bare_sum hJ huJ haJ hau.symm
    change effective G J + (bareContacts G J u - 2) + (bareContacts G J a - 2) ≤ B at hTwo
    omega
  · intro a ha hap
    change bareContacts G Y a = 2
    obtain ⟨haJ,haX⟩ := mem_inter.mp ha
    have haH := (mem_sdiff.mp haX).1
    have he : H.filter (Bare G a) = Y.filter (Bare G a) := by
      apply Subset.antisymm _ (filter_subset_filter _ (sdiff_subset.trans sdiff_subset))
      intro z hz
      obtain ⟨hzH,haz⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hzH,fun hzU =>
        hIso z hzH (mem_filter.mp hzU).2 a haH haz.1.symm⟩,
        fun hzJ => hJ haJ hzJ haz.1.ne haz.1⟩,haz⟩
    have hC : bareContacts G H a = bareContacts G Y a := congrArg card he
    obtain ⟨hc,hce⟩ := bare_row_cut (G := G) (H := H) a
    by_cases haq : a = q
    · subst a
      obtain ⟨hb,hs⟩ := hq8
      exact by omega
    · obtain ⟨hb,hs⟩ := hOther a ha hap haq
      omega

#print axioms four_isolated_exception_cut
end Erdos151.Order67.FourMarkedRanks
