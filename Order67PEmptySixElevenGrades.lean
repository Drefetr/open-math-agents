import Order67PEmptySixGradeCap

/-! Exact selected grades of a local eleven-set in the six-hub branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_missed_terminal_eleven_grades
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hn : J.card = 11) (ht : (J ∩ H).card = 5) (hr : bareContacts G (J \ H) u = 6) :
    let U := H.filter fun y => spokes G H y = 8
    ((J ∩ U).card = 2 ∨ (J ∩ U).card = 3) →
    (J ∩ U).card = 2 ∧
    (∀ x ∈ J ∩ U, bareDegree G x = 9) ∧
    (∀ x ∈ J ∩ (H \ U), bareDegree G x = 10 ∧ spokes G H x = 7) := by
  intro U hk
  obtain ⟨hB,hDef,_,_⟩ := noP_six_missed_terminal_eleven_saturated hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hJ hLocal hu hu8 huJ hn ht hr hk
  let C (x : Fin 67) := if x ∈ H then (if x ∈ U then 9 else 10) else 5
  let D (x : Fin 67) := if x ∈ U then 1 else 0
  let E (x : Fin 67) := if x ∈ H then 5 else 0
  have hBound (x : Fin 67) : bareDegree G x ≤ C x := by
    by_cases hxH : x ∈ H
    · by_cases hxU : x ∈ U
      · simpa [C,hxH,hxU] using noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes
          hAlpha hP hxH (mem_filter.mp hxU).2
      · simpa [C,hxH,hxU] using noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes
          hAlpha hP hCount hxH
    · simpa [C,hxH] using hLow x hxH
  have hPoint (x : Fin 67) : C x + D x = 5 + E x := by
    by_cases hxH : x ∈ H
    · by_cases hxU : x ∈ U <;> simp [C,D,E,hxH,hxU]
    · have hxU : x ∉ U := fun hh => hxH (mem_filter.mp hh).1
      simp [C,D,E,hxH,hxU]
  have hEq := sum_congr (s₁ := J) rfl (fun x _ => hPoint x)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hn] at hEq
  have hD : ∑ x ∈ J, D x = (J ∩ U).card := by
    rw [show (∑ x ∈ J, D x) = ∑ x ∈ J, (if x ∈ U then (1 : ℕ) else 0) from rfl,
      ← sum_filter,show J.filter (fun x => x ∈ U) = J ∩ U by ext; simp,
      sum_const,smul_eq_mul,mul_one]
  have hE : ∑ x ∈ J, E x = 25 := by
    rw [show (∑ x ∈ J, E x) = ∑ x ∈ J, (if x ∈ H then (5 : ℕ) else 0) from rfl,
      ← sum_filter,show J.filter (fun x => x ∈ H) = J ∩ H by ext; simp,
      sum_const,smul_eq_mul,ht]
  rw [hD,hE] at hEq
  change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + 4 = 2 * (J ∩ U).card at hDef
  have hSum := sum_le_sum (s := J) fun x _ => hBound x
  rw [hB] at hSum
  have hk2 : (J ∩ U).card = 2 := by omega
  have hExact (x : Fin 67) (hx : x ∈ J) : bareDegree G x = C x := by
    have hOthers := sum_le_sum (s := J.erase x) fun y _ => hBound y
    have h1 := sum_erase_add J (bareDegree G) hx
    have h2 := sum_erase_add J C hx
    have hh := hBound x
    omega
  refine ⟨hk2,?_,?_⟩
  · intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    simpa [C,hxU,(mem_filter.mp hxU).1] using hExact x hxJ
  · intro x hx
    obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hxX
    refine ⟨by simpa [C,hxH,hxU] using hExact x hxJ,?_⟩
    have hDefx := single_le_sum (s := J ∩ H) (f := fun y => 7 - spokes G H y)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    have hs := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun he => hxU (mem_filter.mpr ⟨hxH,he⟩)
    omega

#print axioms noP_six_missed_terminal_eleven_grades
end Erdos151.Order67.ThirteenHighThirteen
