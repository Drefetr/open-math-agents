import Order67PEmptySevenMixedSingletonOmissions

/-! The high bare row of the exceptional singleton center. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_singleton_exception_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p → bareContacts G U p = 1 →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ u ∉ J ∧
      5 ≤ (J ∩ U).card ∧ (J ∩ X).card + (J ∩ U).card = 7 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 9 ≤
        2 * (J ∩ U).card ∧
      ((∀ b ∉ H, bareContacts G J b ≤ 2) ∨
        ((J ∩ U).card = 6 ∧ bareDegree G p = 10 ∧ spokes G H p = 6 ∧
          ∀ a ∈ X, a ≠ p → bareContacts G U a ≠ 2 → Bare G p a)) := by
  intro U X u hu p hp hup hp1
  let A := X.filter fun a => bareContacts G U a = 2
  have hUH : U ⊆ H := filter_subset _ _
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH,hH,show U.card = 7 from hCount]
  have hZ : (U.filter fun x => bareContacts G H x = 0).card = 0 := by
    have he : U.filter (fun x => bareContacts G H x = 0) =
        H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,and_assoc]
    rw [he,hNoIso]
  obtain ⟨hInact,_,hA2⟩ := noP_seven_mixed_isolate_free_profile hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ
  change (X.filter fun x => bareContacts G U x = 0).card = 1 at hInact
  change A.card = 2 at hA2
  obtain ⟨r,hr⟩ := card_pos.mp (by rw [hInact]; decide :
    0 < (X.filter fun x => bareContacts G U x = 0).card)
  obtain ⟨hrX,hr0⟩ := mem_filter.mp hr
  have hpH := (mem_sdiff.mp hp).1
  have hp8 : spokes G H p ≠ 8 := fun he =>
    (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH,he⟩)
  obtain ⟨J,hJ,_,hpJ,huJ,_,_,_,hBudget,_,_,hk,hWidth,_,_,_,hSpill⟩ :=
    noP_seven_mixed_star_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (hUH hu) (mem_filter.mp hu).2 hpH hp8 hup
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  refine ⟨J,hJ,hpJ,huJ,by omega,hWidth,hBudget,?_⟩
  by_cases hCap : ∀ b ∉ H, bareContacts G J b ≤ 2
  · exact Or.inl hCap
  push Not at hCap
  obtain ⟨b,hb,hBad⟩ := hCap
  obtain ⟨hk6,_,hp10,_,hR,hNoDouble⟩ := hSpill b hb hBad
  have hp6 := (hR r hrX hr0).1
  let Y := (X \ A).erase p
  have hpNotA : p ∉ A := fun h => by
    have hh : bareContacts G U p = 2 := (mem_filter.mp h).2
    omega
  have hY3 : Y.card = 3 := by
    change ((X \ A).erase p).card = 3
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hp,hpNotA⟩),card_sdiff_of_subset (filter_subset _ _),
      hX6,hA2]
  have hX3 : (X.filter (Bare G p)).card = 3 := by
    have hh := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr hUH] at hh
    have he := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) p
    change bareContacts G X p + bareContacts G U p = bareContacts G H p at hh
    change bareContacts G X p = 3
    omega
  have hSub : X.filter (Bare G p) ⊆ Y := by
    intro a ha
    obtain ⟨haX,hpa⟩ := mem_filter.mp ha
    exact mem_erase.mpr ⟨hpa.1.ne.symm,mem_sdiff.mpr ⟨haX,fun h => hNoDouble a haX (mem_filter.mp h).2 hpa⟩⟩
  have hY : X.filter (Bare G p) = Y := eq_of_subset_of_card_le hSub (by rw [hX3,hY3])
  refine Or.inr ⟨hk6,hp10,hp6,?_⟩
  intro a ha hap ha2
  have hh : a ∈ Y := mem_erase.mpr ⟨hap,mem_sdiff.mpr ⟨ha,fun h => ha2 (mem_filter.mp h).2⟩⟩
  rw [← hY] at hh
  exact (mem_filter.mp hh).2

#print axioms noP_seven_mixed_singleton_exception_row

end Erdos151.Order67.ThirteenHighThirteen
