import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksExceptionCut
import Order67FourMarkedRanksNineSevenTerminal
import Order67PEmptyFourMaximum


/-! The exceptional near-spoke profile forces all high grades at most nine. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_exception_grade_cap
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
    let Y := X \ J
    (∀ z ∈ H, bareDegree G z ≤ 9) ∧
      (∀ z ∈ Y, ∃ a ∈ T, bareDegree G a = 9 ∧ spokes G H a = 7 ∧ Bare G a z) := by
  intro U X T Y
  have hNoMixed (a : Fin 67) (ha : a ∈ H) (ha8 : spokes G H a = 8)
      (v : Fin 67) (hv : v ∈ H) (_ : spokes G H v ≠ 8) : ¬ Bare G a v :=
    fun h => hIso a ha ha8 v hv h.1
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw1,hw2⟩ => h.2 ⟨w,hw2,hw1⟩⟩
  obtain ⟨hCols,hRows,hp0⟩ :=
    four_isolated_exception_cut hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hu hu8 huJ
      hJ hLocal hn ht hr h12 hp hq hpq hp7 hq8 hOther
  have hpNone (z : Fin 67) (hz : z ∈ H) : ¬ Bare G p z := by
    intro h
    have hh : 0 < bareContacts G H p := card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,h⟩⟩
    omega
  have hU4 : U.card = 4 := hCount
  have hX9 : X.card = 9 := by
    change (H \ U).card = 9
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hU4]
  obtain ⟨hWidth,hCases⟩ :=
    four_isolated_near_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hu hu8 huJ hJ hLocal hn ht hr
  have hk3 : (J ∩ U).card = 3 := by
    rcases hCases with h | h | ⟨_,hk,_,_⟩
    · omega
    · omega
    · exact hk
  have hY4 : Y.card = 4 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have he : (J ∩ H) ∩ U = J ∩ U := by ext x; simp only [U,mem_inter,mem_filter]; tauto
    have he' : (J ∩ H) \ U = T := by ext x; simp [T,X,and_assoc]
    rw [he,he',hk3] at hPart
    have hh := card_sdiff_add_card_inter X J
    rw [inter_comm X J,hX9] at hh
    change Y.card + T.card = 9 at hh
    omega
  have hNbr (z : Fin 67) (hz : z ∈ Y) :
      ∃ a ∈ T, bareDegree G a = 9 ∧ spokes G H a = 7 ∧ Bare G a z := by
    have hTwo : (T.filter (Bare G z)).card = 2 := hCols z hz
    obtain ⟨a,ha,c,hc,hac⟩ := one_lt_card.mp (show 1 < (T.filter (Bare G z)).card by omega)
    have hzH := (mem_sdiff.mp (mem_sdiff.mp hz).1).1
    have hTake (a : Fin 67) (ha : a ∈ T.filter (Bare G z)) (haq : a ≠ q) :
        ∃ a ∈ T, bareDegree G a = 9 ∧ spokes G H a = 7 ∧ Bare G a z := by
      obtain ⟨haT,hza⟩ := mem_filter.mp ha
      have hap : a ≠ p := fun he => hpNone z hzH (he ▸ hSymm hza)
      obtain ⟨hab,has⟩ := hOther a haT hap haq
      exact ⟨a,haT,hab,has,hSymm hza⟩
    by_cases haq : a = q
    · exact hTake c hc (fun hcq => hac (haq.trans hcq.symm))
    · exact hTake a ha haq
  refine ⟨?_,hNbr⟩
  intro z hzH
  have h11 := four_no_mixed_no_eleven hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoMixed hzH
  have h12z := four_bare_grade_ne_twelve hG hNo14 hH hLow hSpokes hAlpha hP hCount hzH
  have h13 := bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hzH
  have hLe := (bare_degree_le_independence_number G z).trans (show G.indepNum ≤ 13 by rcases hAlpha with h | h <;> omega)
  by_contra! h
  have hb10 : bareDegree G z = 10 := by omega
  have hzU : z ∉ U := fun he => by
    have hh := eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
      hzH (mem_filter.mp he).2
    omega
  have hzX : z ∈ X := mem_sdiff.mpr ⟨hzH,hzU⟩
  have hzJ : z ∉ J := by
    intro he
    have hzT : z ∈ T := mem_inter.mpr ⟨he,hzX⟩
    by_cases hzp : z = p
    · subst z
      have hh := hp7.1
      omega
    by_cases hzq : z = q
    · subst z
      have hh := hq8.1
      omega
    have hh := (hOther z hzT hzp hzq).1
    omega
  have hzY : z ∈ Y := mem_sdiff.mpr ⟨hzX,hzJ⟩
  obtain ⟨a,haT,ha9,ha7,haz⟩ := hNbr z hzY
  have haH := (mem_sdiff.mp (mem_inter.mp haT).2).1
  have hap : a ≠ p := fun h => hpNone z hzH (h ▸ haz)
  obtain ⟨K,_,_,_,_,_,_,hKeep,_,hΔ,_⟩ :=
    four_isolated_nine_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso haH ha7 ha9
  have hzK : z ∈ K := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ z,haz⟩,hzH⟩)
  have hSp := single_le_sum (s := K ∩ H) (f := fun v => 7 - spokes G H v)
    (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hzK,hzH⟩)
  have hW := four_isolated_weighted_grade hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hzH
  change 2 * bareDegree G z + (if z ∈ U then 2 else 0) ≤ 18 + (7 - spokes G H z) at hW
  rw [if_neg hzU,add_zero] at hW
  have hz5 : spokes G H z = 5 := by omega
  let N := H.filter (Bare G z)
  have hN5 : N.card = 5 := by
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) z
    change bareContacts G H z = 5
    omega
  have hNX : N ⊆ X := by
    intro v hv
    obtain ⟨hvH,hzv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvH,fun hvU => hIso v hvH (mem_filter.mp hvU).2 z hzH hzv.1.symm⟩
  have hNI : N ∩ J = T.filter (Bare G z) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvN,hvJ⟩ := mem_inter.mp hv
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hNX hvN⟩,(mem_filter.mp hvN).2⟩
    · intro hv
      obtain ⟨hvT,hzv⟩ := mem_filter.mp hv
      obtain ⟨hvJ,hvX⟩ := mem_inter.mp hvT
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hvX).1,hzv⟩,hvJ⟩
  have hEq : N \ J = Y.erase z := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨hvN,hvJ⟩ := mem_sdiff.mp hv
      exact mem_erase.mpr ⟨(mem_filter.mp hvN).2.1.ne.symm,mem_sdiff.mpr ⟨hNX hvN,hvJ⟩⟩
    · have hCard := card_sdiff_add_card_inter N J
      rw [hNI,hN5,show (T.filter (Bare G z)).card = 2 from hCols z hzY] at hCard
      rw [card_erase_of_mem hzY,hY4]
      omega
  have hPos : 0 < ((Y.filter (Bare G a)).erase z).card := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hzY,haz⟩),
      show (Y.filter (Bare G a)).card = 2 from hRows a haT hap]
    decide
  obtain ⟨w,hw⟩ := card_pos.mp hPos
  obtain ⟨hwz,hwY,haw⟩ := (mem_erase.mp hw).imp_right mem_filter.mp
  have hwN : w ∈ N \ J := hEq.symm ▸ mem_erase.mpr ⟨hwz,hwY⟩
  have hzw := (mem_filter.mp (mem_sdiff.mp hwN).1).2
  exact haz.2 ⟨w,haw.1.symm,hzw.1.symm⟩

#print axioms four_isolated_exception_grade_cap
end Erdos151.Order67.FourMarkedRanks
