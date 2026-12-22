import Order67ThirteenHighElevenTwoNearTenGrades
import Order67ThirteenHighElevenTwoIsolatePure
import Order67ThirteenHighElevenTwoNineSixPure
import Order67ThirteenHighElevenTwoTenPure

/-! A narrow near-ten set cannot select two highs with nonbare edges. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_near_ten_impure_pair
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hu : u ∈ isolates G H)
    (hJ : G.IsIndepSet J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hr : 6 ≤ bareContacts G (J \ H) u)
    (hx : x ∈ J ∩ H) (hy : y ∈ J ∩ H) (hxy : x ≠ y)
    (hImpX : ¬ (∀ v, G.Adj x v → Bare G x v))
    (hImpY : ¬ (∀ v, G.Adj y v → Bare G y v)) : False := by
  let S := J ∩ H
  let U := isolates G H
  let k := (J ∩ U).card
  let P := S.filter (fun z => bareDegree G z = 10)
  let d := fun z => 7 - spokes G H z
  let δ := sevenDeficit G H J
  obtain ⟨_,hS,hk,hRaw,hδ,hP⟩ := rank_eleven_two_eights_near_ten_budget
    c hH hAlpha hTwo hu hJ hn ht hr
  obtain ⟨hPairGrade,hExact⟩ := rank_eleven_two_eights_near_ten_grades c hH hAlpha hTwo hn hS hRaw
  change S.card = 4 at hS
  change k ≤ 1 at hk
  change δ ≤ 5 + 3 * k at hδ
  change k = 1 → 2 ≤ P.card at hP
  obtain ⟨hCap,hTenCap⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  have hDImp (z : Fin 67) (hz : z ∈ S) (h : ¬ (∀ v, G.Adj z v → Bare G z v)) :
      (bareDegree G z = 10 → 5 ≤ d z) ∧ (bareDegree G z = 9 → 2 ≤ d z) := by
    have hzH := (mem_inter.mp hz).2
    constructor
    · intro h10
      have hc : ¬ 3 ≤ spokes G H z := fun h3 =>
        h (rank_eleven_two_eights_ten_pure c hH hAlpha hTwo hzH h10 h3)
      change 5 ≤ 7 - spokes G H z
      omega
    · intro h9
      have h6 : spokes G H z ≠ 6 := fun he =>
        h (rank_eleven_two_eights_nine_six_pure c hH hAlpha hTwo hzH h9 he)
      have hEnv := rank_eleven_two_eights_pointwise_eight_deficit c hH hAlpha hTwo hzH
      change 2 ≤ 7 - spokes G H z
      omega
  have hPairD : d x + d y ≤ δ := by
    have h := sum_le_sum_of_subset_of_nonneg (f := d)
      (insert_subset hx (singleton_subset_iff.mpr hy)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hxy),sum_singleton] at h
    exact h
  have hTripleD (z : Fin 67) (hz : z ∈ S) (hzx : z ≠ x) (hzy : z ≠ y) :
      d x + d y + d z ≤ δ := by
    have h := sum_le_sum_of_subset_of_nonneg (f := d)
      (insert_subset hz (insert_subset hx (singleton_subset_iff.mpr hy)))
      (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simp [hzx,hzy]),sum_insert (by simpa using hxy),sum_singleton] at h
    change _ ≤ δ at h
    omega
  have hX := hDImp x hx hImpX
  have hY := hDImp y hy hImpY
  have hBX := hCap x (mem_inter.mp hx).2
  have hBY := hCap y (mem_inter.mp hy).2
  by_cases hZero : k = 0
  · have hδ5 : δ ≤ 5 := by omega
    have hl (z : Fin 67) (hz : z ∈ S) (hi : ¬ (∀ v, G.Adj z v → Bare G z v)) :
        bareDegree G z ≤ 8 := by
      have he : bareDegree G z = 8 + d z := hExact hδ5 z hz
      have hd := hDImp z hz hi
      have hMax := hCap z (mem_inter.mp hz).2
      have h9 : bareDegree G z ≠ 9 := fun h => by have := hd.2 h; omega
      have h10 : bareDegree G z ≠ 10 := fun h => by have := hd.1 h; omega
      omega
    exact hPairGrade x hx y hy hxy ⟨hl x hx hImpX,hl y hy hImpY⟩
  · have hk1 : k = 1 := by omega
    have hp2 := hP hk1
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (J ∩ U).card from by omega)
    have hiU := (mem_inter.mp hi).2
    have hiS : i ∈ S := mem_inter.mpr ⟨(mem_inter.mp hi).1,isolates_subset hiU⟩
    have hi8 := rank_eleven_isolated_high_grade_eight
      (rank_eleven_two_eights_high_isolation c hH hAlpha hTwo) hiU
    have hiPure := rank_eleven_two_eights_isolate_pure c hH hAlpha hTwo hiU
    have hxi : x ≠ i := fun h => hImpX (h.symm ▸ hiPure)
    have hyi : y ≠ i := fun h => hImpY (h.symm ▸ hiPure)
    have hx9 : 9 ≤ bareDegree G x := by
      have := hPairGrade x hx i hiS hxi
      omega
    have hy9 : 9 ≤ bareDegree G y := by
      have := hPairGrade y hy i hiS hyi
      omega
    have hSub : P ⊆ S := filter_subset _ _
    have hAny (a b : Fin 67) (hb : bareDegree G b ≠ 10) :
        ∃ z ∈ P, z ≠ a ∧ z ≠ b := by
      have hne : ¬ P ⊆ {a} := by
        intro he
        have hh := card_le_card he
        rw [card_singleton] at hh
        omega
      obtain ⟨z,hz,hh⟩ := Finset.not_subset.mp hne
      exact ⟨z,hz,fun he => hh (mem_singleton.mpr he),
        fun he => hb (he ▸ (mem_filter.mp hz).2)⟩
    have hPD (z : Fin 67) (hz : z ∈ P) : 2 ≤ d z := by
      have hc := hTenCap z (mem_inter.mp (hSub hz)).2 (mem_filter.mp hz).2
      change 2 ≤ 7 - spokes G H z
      omega
    by_cases hx10 : bareDegree G x = 10
    · by_cases hy10 : bareDegree G y = 10
      · have := hX.1 hx10
        have := hY.1 hy10
        omega
      · obtain ⟨z,hz,hzx,hzy⟩ := hAny x y hy10
        have := hTripleD z (hSub hz) hzx hzy
        have := hX.1 hx10
        have := hY.2 (by omega)
        have := hPD z hz
        omega
    · by_cases hy10 : bareDegree G y = 10
      · obtain ⟨z,hz,hzy,hzx⟩ := hAny y x hx10
        have := hTripleD z (hSub hz) hzx hzy
        have := hY.1 hy10
        have := hX.2 (by omega)
        have := hPD z hz
        omega
      · have hPS : P ⊆ ((S.erase x).erase y).erase i := by
          intro z hz
          have hb := (mem_filter.mp hz).2
          exact mem_erase.mpr ⟨by rintro rfl; omega,
            mem_erase.mpr ⟨by rintro rfl; exact hy10 hb,
              mem_erase.mpr ⟨by rintro rfl; exact hx10 hb,hSub hz⟩⟩⟩
        have hy' : y ∈ S.erase x := mem_erase.mpr ⟨Ne.symm hxy,hy⟩
        have hi' : i ∈ (S.erase x).erase y := mem_erase.mpr
          ⟨Ne.symm hyi,mem_erase.mpr ⟨Ne.symm hxi,hiS⟩⟩
        have h := card_le_card hPS
        rw [card_erase_of_mem hi',card_erase_of_mem hy',card_erase_of_mem hx,hS] at h
        omega

#print axioms rank_eleven_two_eights_near_ten_impure_pair
end Erdos151.Order67
