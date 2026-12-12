import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksNearTerminal
import Order67FourMarkedRanksPurity
import Order67FourMarkedRanksNoTenTwo
import Order67PEmptyFourMaximum


/-! Two selected highs with nonbare low edges force one exact twelve profile. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

set_option maxHeartbeats 1000000 in
open Classical in
theorem four_isolated_near_two_impure_profile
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
    {x y : Fin 67} (hx : x ∈ J ∩ H) (hy : y ∈ J ∩ H) (hxy : x ≠ y)
    (hBadX : ∃ z ∉ H, G.Adj x z ∧ ¬ Bare G x z)
    (hBadY : ∃ z ∉ H, G.Adj y z ∧ ¬ Bare G y z) :
    let U := H.filter fun a => spokes G H a = 8
    let T := J ∩ (H \ U)
    J.card = 12 ∧ T.card = 5 ∧
    ∃ p ∈ T, ∃ q ∈ T, p ≠ q ∧
      (bareDegree G p = 7 ∧ spokes G H p = 7) ∧
      (bareDegree G q = 8 ∧ spokes G H q = 6) ∧
      ∀ a ∈ T, a ≠ p → a ≠ q → bareDegree G a = 9 ∧ spokes G H a = 7 := by
  intro U T
  let X := H \ U
  let S := J ∩ H
  let k := (J ∩ U).card
  let b := bareDegree G
  let d (a : Fin 67) := 7 - spokes G H a
  let Δ := ∑ a ∈ S, d a
  let B := ∑ a ∈ J, b a
  have hNoMixed (a : Fin 67) (ha : a ∈ H) (ha8 : spokes G H a = 8)
      (v : Fin 67) (hv : v ∈ H) (_ : spokes G H v ≠ 8) : ¬ Bare G a v :=
    fun h => hIso a ha ha8 v hv h.1
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 4 from hCount]
  have hBad (a : Fin 67) (ha : a ∈ S) (hna : ∃ z ∉ H, G.Adj a z ∧ ¬ Bare G a z) :
      a ∈ T ∧ b a ≤ 9 ∧ (b a = 9 → 2 ≤ d a) ∧ (b a = 8 → 1 ≤ d a) := by
    obtain ⟨haJ,haH⟩ := mem_inter.mp ha
    obtain ⟨z,hz,haz,hna⟩ := hna
    have haU : a ∉ U := fun h => hna
      (eight_spoke_low_purity hG hNo14 hH hLow hSpokes hAlpha hP a haH (mem_filter.mp h).2 z hz haz)
    have haX : a ∈ X := mem_sdiff.mpr ⟨haH,haU⟩
    have ha8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
    have haS := hSpokes a haH
    have hW := four_isolated_weighted_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH
    change 2 * b a + (if a ∈ U then 2 else 0) ≤ 18 + d a at hW
    rw [if_neg haU,add_zero] at hW
    have hTen : b a ≠ 10 := by
      intro ha10
      have hsub : H.filter (Bare G a) ⊆ X.erase a := by
        intro v hv
        obtain ⟨hvH,hav⟩ := mem_filter.mp hv
        exact mem_erase.mpr ⟨hav.1.ne.symm,mem_sdiff.mpr ⟨hvH,fun h =>
          hIso v hvH (mem_filter.mp h).2 a haH hav.1.symm⟩⟩
      have hc := card_le_card hsub
      rw [card_erase_of_mem haX,hX9] at hc
      change bareContacts G H a ≤ 8 at hc
      obtain ⟨hcut,he⟩ := bare_row_cut (G := G) (H := H) a
      have h2 : spokes G H a ≠ 2 := fun h =>
        four_isolated_no_ten_two hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed haH h ha10
      change bareDegree G a = 10 at ha10
      change 2 * bareDegree G a ≤ 18 + (7 - spokes G H a) at hW
      exact hna (four_isolated_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH haz
        (Or.inl ⟨ha10,by omega,by omega⟩))
    have h11 := four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed haH
    have h12 := four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount haH
    have h13 := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP haH
    have hUpper := (bare_degree_le_independence_number G a).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
    change b a ≤ 13 at hUpper
    change b a ≠ 11 at h11
    change b a ≠ 12 at h12
    change b a ≠ 13 at h13
    refine ⟨mem_inter.mpr ⟨haJ,haX⟩,by omega,?_,?_⟩
    · intro h9
      change 2 ≤ 7 - spokes G H a
      by_contra! hh
      have h67 : spokes G H a = 6 ∨ spokes G H a = 7 := by omega
      rcases h67 with h6 | h7
      · exact hna (four_isolated_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH haz
          (Or.inr (Or.inr (Or.inl ⟨h9,h6,hz⟩))))
      · exact hna (four_isolated_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH haz
          (Or.inr (Or.inl ⟨h9,h7⟩)))
    · intro h8
      change 1 ≤ 7 - spokes G H a
      by_contra! hh
      have h7 : spokes G H a = 7 := by omega
      exact hna (four_isolated_low_purity hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH haz
        (Or.inr (Or.inr (Or.inr ⟨h8,h7,hz⟩))))
  obtain ⟨hxT,hx9,hxD9,hxD8⟩ := hBad x hx hBadX
  obtain ⟨hyT,hy9,hyD9,hyD8⟩ := hBad y hy hBadY
  let V := T \ {x,y}
  have hPair : ({x,y} : Finset (Fin 67)) ⊆ T := insert_subset hxT (singleton_subset_iff.mpr hyT)
  have hVcard : V.card + 2 = T.card := by
    have hh := card_sdiff_add_card_eq_card hPair
    rw [card_pair hxy] at hh
    exact hh
  have hVT : V ⊆ T := sdiff_subset
  have hTS : T ⊆ S := inter_subset_inter Subset.rfl sdiff_subset
  have hδPart : (∑ a ∈ V, d a) + d x + d y ≤ Δ := by
    have hh := sum_sdiff (f := d) hPair
    rw [sum_insert (by simp [hxy]),sum_singleton,←add_assoc] at hh
    exact hh.le.trans (sum_le_sum_of_subset_of_nonneg hTS (fun _ _ _ => Nat.zero_le _))
  have hbPart : (∑ a ∈ V, b a) + b x + b y = ∑ a ∈ T, b a := by
    have hh := sum_sdiff (f := b) hPair
    rw [sum_insert (by simp [hxy]),sum_singleton,←add_assoc] at hh
    exact hh
  have hVw (a : Fin 67) (ha : a ∈ V) : 2 * b a ≤ 18 + d a := by
    obtain ⟨_,haH,haU⟩ := (mem_inter.mp (hVT ha)).imp_right mem_sdiff.mp
    have hh := four_isolated_weighted_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH
    change 2 * b a + (if a ∈ U then 2 else 0) ≤ 18 + d a at hh
    simpa [haU] using hh
  have hVsum := sum_le_sum hVw
  rw [←mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at hVsum
  have hSU : J ∩ U ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hST : S \ (J ∩ U) = T := by
    ext a
    simp only [S,T,U,mem_inter,mem_sdiff,mem_filter]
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
  obtain ⟨hWidth,hCase⟩ :=
    four_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hu hu8 huJ hJ hLocal hn ht hr
  change S.card + 16 = 2 * J.card at hWidth
  change (J.card = 10 ∧ k = 1 ∧ Δ ≤ 4 ∧ 67 ≤ B) ∨
    (J.card = 11 ∧ ((k = 2 ∧ Δ ≤ 2) ∨ (k = 3 ∧ Δ ≤ 5)) ∧ 77 ≤ B) ∨
    (J.card = 12 ∧ k = 3 ∧ Δ ≤ 1 ∧ 86 ≤ B) at hCase
  have hxLim : b x ≤ 7 ∨ (b x = 8 ∧ 1 ≤ d x) ∨ (b x = 9 ∧ 2 ≤ d x) := by
    by_cases h9 : b x = 9
    · exact Or.inr (Or.inr ⟨h9,hxD9 h9⟩)
    · by_cases h8 : b x = 8
      · exact Or.inr (Or.inl ⟨h8,hxD8 h8⟩)
      · exact Or.inl (by omega)
  have hyLim : b y ≤ 7 ∨ (b y = 8 ∧ 1 ≤ d y) ∨ (b y = 9 ∧ 2 ≤ d y) := by
    by_cases h9 : b y = 9
    · exact Or.inr (Or.inr ⟨h9,hyD9 h9⟩)
    · by_cases h8 : b y = 8
      · exact Or.inr (Or.inl ⟨h8,hyD8 h8⟩)
      · exact Or.inl (by omega)
  rcases hCase with ⟨hn',hk,hδ,hB⟩ | ⟨hn',hk,hB⟩ | ⟨hn',hk,hδ,hB⟩
  · rcases hxLim with hx | hx | hx <;> rcases hyLim with hy | hy | hy <;> omega
  · rcases hk with hk | hk <;>
      rcases hxLim with hx | hx | hx <;> rcases hyLim with hy | hy | hy <;> omega
  · have hT5 : T.card = 5 := by omega
    have hPairTypes : (b x = 7 ∧ d x = 0 ∧ b y = 8 ∧ d y = 1) ∨
        (b y = 7 ∧ d y = 0 ∧ b x = 8 ∧ d x = 1) := by
      rcases hxLim with hx | hx | hx <;> rcases hyLim with hy | hy | hy <;> omega
    have hVδ : (∑ a ∈ V, d a) = 0 := by rcases hPairTypes with h | h <;> omega
    have hVb : (∑ a ∈ V, b a) = ∑ _a ∈ V, 9 := by
      rw [sum_const,smul_eq_mul]
      rcases hPairTypes with h | h <;> omega
    have hOther (a : Fin 67) (ha : a ∈ V) : b a = 9 ∧ spokes G H a = 7 := by
      have hDef (z : Fin 67) (hz : z ∈ V) : d z = 0 := by
        have hOne := single_le_sum (s := V) (f := d) (fun _ _ => Nat.zero_le _) hz
        omega
      have hLe (z : Fin 67) (hz : z ∈ V) : b z ≤ 9 := by
        have hh := hVw z hz
        rw [hDef z hz] at hh
        omega
      obtain ⟨_,haH,haU⟩ := (mem_inter.mp (hVT ha)).imp_right mem_sdiff.mp
      have hs := hSpokes a haH
      have hn8 : spokes G H a ≠ 8 := fun h => haU (mem_filter.mpr ⟨haH,h⟩)
      have hd := hDef a ha
      change 7 - spokes G H a = 0 at hd
      exact ⟨(sum_eq_sum_iff_of_le hLe).mp hVb a ha,by omega⟩
    have hSeven (z : Fin 67) (hz : z ∈ T) (hd : d z = 0) : spokes G H z = 7 := by
      obtain ⟨_,hzH,hzU⟩ := (mem_inter.mp hz).imp_right mem_sdiff.mp
      have hs := hSpokes z hzH
      have hn8 : spokes G H z ≠ 8 := fun h => hzU (mem_filter.mpr ⟨hzH,h⟩)
      change 7 - spokes G H z = 0 at hd
      omega
    have hSix (z : Fin 67) (hd : d z = 1) : spokes G H z = 6 := by
      change 7 - spokes G H z = 1 at hd
      omega
    refine ⟨hn',hT5,?_⟩
    rcases hPairTypes with ⟨hxB,hxD,hyB,hyD⟩ | ⟨hyB,hyD,hxB,hxD⟩
    · refine ⟨x,hxT,y,hyT,hxy,⟨hxB,hSeven x hxT hxD⟩,⟨hyB,hSix y hyD⟩,?_⟩
      intro a ha hax hay
      exact hOther a (mem_sdiff.mpr ⟨ha,by simp [hax,hay]⟩)
    · refine ⟨y,hyT,x,hxT,hxy.symm,⟨hyB,hSeven y hyT hyD⟩,⟨hxB,hSix x hxD⟩,?_⟩
      intro a ha hay hax
      exact hOther a (mem_sdiff.mpr ⟨ha,by simp [hax,hay]⟩)

#print axioms four_isolated_near_two_impure_profile
end Erdos151.Order67.FourMarkedRanks
