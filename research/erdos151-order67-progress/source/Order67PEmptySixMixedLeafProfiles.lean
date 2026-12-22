import Order67PEmptySixPairedFinish

/-! The six mixed leaves have four possible distributions over seven centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_six_mixed_leaf_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let L (p : Fin 67) := bareContacts G U p
    let s := (X.filter (fun p => L p = 1)).card
    let d := (X.filter (fun p => L p = 2)).card
    G.IsIndepSet U ∧
      (∀ u ∈ U, bareContacts G X u = 1) ∧
      (∀ p ∈ X, L p ≤ 2) ∧
      ((s = 6 ∧ d = 0) ∨ (s = 4 ∧ d = 1) ∨ (s = 2 ∧ d = 2) ∨ (s = 0 ∧ d = 3)) := by
  intro U X L s d
  have hUI : G.IsIndepSet (U : Set (Fin 67)) := by
    intro a ha b hb _ hab
    obtain ⟨haH,ha8⟩ := mem_filter.mp ha
    obtain ⟨hbH,hb8⟩ := mem_filter.mp hb
    exact noP_six_hubs_high_independent hG hNo14 hH hLow hSpokes hAlpha hP hCount haH ha8 hbH hb8 hab
  have hOne (u : Fin 67) (hu : u ∈ U) : bareContacts G X u = 1 := by
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    obtain ⟨_,hH1,_⟩ := noP_six_all_hubs_grade_nine_pure hG hNo14 hH hLow hSpokes hAlpha hP hCount u huH hu8
    have hEq : X.filter (Bare G u) = H.filter (Bare G u) := by
      ext x
      simp only [X,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hx => hUI hu hx h.2.1.ne h.2.1⟩,h.2⟩⟩
    change (X.filter (Bare G u)).card = 1
    rw [hEq]
    exact hH1
  have hCap (p : Fin 67) (hp : p ∈ X) : L p ≤ 2 := by
    by_contra! hn
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < L p by omega)
    obtain ⟨huU,hpu⟩ := mem_filter.mp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp huU
    have hpH := (mem_sdiff.mp hp).1
    have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,huz,hpz⟩ => hpu.2 ⟨z,hpz,huz⟩⟩
    obtain ⟨J,hJ,_,hpJ,_,_,_,_,hk,_⟩ :=
      noP_six_bare_high_edge_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hpH hup
    have hSub : U.filter (Bare G p) ⊆ U \ J := by
      intro x hx
      obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxU,fun hxJ => hJ hpJ hxJ hpx.1.ne hpx.1⟩
    have hC := card_le_card hSub
    have hPart := card_sdiff_add_card_inter U J
    change (J ∩ U).card = 4 ∨ (J ∩ U).card = 5 at hk
    rw [inter_comm U J,show U.card = 6 from hCount] at hPart
    change L p ≤ (U \ J).card at hC
    omega
  have hLsum := sum_congr (s₁ := U) rfl hOne
  rw [sum_const,smul_eq_mul,mul_one,show U.card = 6 from hCount] at hLsum
  rw [sum_bareContacts_comm U X] at hLsum
  change (∑ p ∈ X, L p) = 6 at hLsum
  have hVal (p : Fin 67) (hp : p ∈ X) : L p =
      (if L p = 1 then 1 else 0) + (if L p = 2 then 2 else 0) := by
    have h := hCap p hp
    interval_cases (L p) <;> simp_all
  have hEq := sum_congr (s₁ := X) rfl hVal
  rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hEq
  change (∑ p ∈ X, L p) = s + d * 2 at hEq
  exact ⟨hUI,hOne,hCap,by omega⟩

#print axioms noP_six_mixed_leaf_profiles
end Erdos151.Order67.ThirteenHighThirteen
