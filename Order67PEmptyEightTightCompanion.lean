import Order67PEmptyEightPairedOmissions
import Order67PEmptyEightMixedFiveTerminal

/-! A saturated omitted-hub budget forces an inactive companion. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_tight_leaf_companion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) {m : ℕ} {u p : Fin 67} :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let P := U.filter fun u => bareContacts G U u = 1
    2 * m + (∑ x ∈ X, bareContacts G U x) = 8 →
    u ∈ U → p ∈ X → Bare G u p → 3 ≤ m + bareContacts G U p →
    bareContacts G U p + m = 3 ∧
    ∃ (q : Fin 67) (J : Finset (Fin 67)), q ≠ p ∧ q ∈ X ∧ bareContacts G U q = 0 ∧
      J ∩ X = {p,q} ∧ (J ∩ U).card = 5 ∧
      (P \ J).card = m ∧
      G.IsIndepSet J ∧ OrdinaryLocal G J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ u ∉ J ∧
      bareContacts G (J \ H) u = 5 ∧
      (∀ x ∈ J ∩ H, bareDegree G x = 9 ∧ (x ∉ U → spokes G H x = 7)) ∧
      (∀ y ∈ (H \ J).erase u, (if y ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) y) := by
  intro U X P hInc hu hp hup hEnough
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hUH : U ⊆ H := filter_subset _ _
  have hOne (x : Fin 67) (hx : x ∈ U) : bareContacts G H x = 1 :=
    noP_eight_all_hubs_have_one_bare_high_contact hG hNo14 hH hLow hSpokes hAlpha hP hCount
      x (mem_filter.mp hx).1 (mem_filter.mp hx).2
  have hPm : P.card = 2 * m := noP_eight_paired_hubs_card hH hCount hOne hInc
  obtain ⟨J,hJ,hLoc,hpJ,huJ,hn,hJH,hRet,hBudget,hRaw,hCases⟩ :=
    noP_eight_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount huH hu8 hpH hp8 hup
  let T := J ∩ X
  have hpT : p ∈ T := mem_inter.mpr ⟨hpJ,hp⟩
  have hPair := noP_eight_paired_omissions hUH hOne hJ
  change P.card ≤ 2 * (P \ J).card at hPair
  have hBound := noP_eight_selected_centres_omission_bound hUH hOne hJ
    (inter_subset_left : T ⊆ J) (inter_subset_right : T ⊆ X)
  change (P \ J).card + (∑ x ∈ T, bareContacts G U x) ≤ (U \ J).card at hBound
  have hUp := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 8 from hCount] at hUp
  have hpSum := single_le_sum (s := T) (f := fun x => bareContacts G U x)
    (fun _ _ => Nat.zero_le _) hpT
  have hk : (J ∩ U).card = 5 := by
    rcases hCases with h | h
    · exact h.1
    · have hh : (J ∩ U).card = 6 := h.1
      omega
  have hT2 : T.card = 2 := by
    have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl hUH
    have h := card_sdiff_add_card_eq_card hSub
    have he : (J ∩ H) \ (J ∩ U) = T := by ext x; simp [T,X,U]; tauto
    rw [he,hk,hJH] at h
    omega
  obtain ⟨q,hqEq⟩ := card_eq_one.mp (show (T.erase p).card = 1 by
    rw [card_erase_of_mem hpT,hT2])
  obtain ⟨hqp,hqT⟩ := mem_erase.mp (show q ∈ T.erase p from hqEq.symm ▸ mem_singleton_self _)
  have hTE : T = {p,q} := by rw [←insert_erase hpT,hqEq]
  rw [hTE,sum_pair hqp.symm] at hBound
  have hq0 : bareContacts G U q = 0 := by omega
  have hGrade := (noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha hP hCount
    huH hu8 hpH hp8 hup.1).2
  obtain ⟨hDef,hCut⟩ := noP_eight_mixed_five_saturates hk hBudget
  have hTypes := noP_eight_mixed_five_selected_high_grades hLow hSpokes hGrade hn hJH hRaw hDef
  refine ⟨by omega,q,J,hqp,(mem_inter.mp hqT).2,hq0,hTE,hk,by omega,hJ,hLoc,hn,hJH,huJ,hRet,?_,?_⟩
  · intro x hx
    obtain ⟨hb,hc⟩ := hTypes x hx
    exact ⟨hb,fun h => hc (fun he => h (mem_filter.mpr ⟨(mem_inter.mp hx).2,he⟩))⟩
  · intro x hx
    have hxH := (mem_sdiff.mp (mem_of_mem_erase hx)).1
    have he := hCut x hx
    by_cases h : spokes G H x = 8
    · have hxU : x ∈ U := mem_filter.mpr ⟨hxH,h⟩
      rw [if_pos h] at he
      rwa [if_pos hxU]
    · have hxU : x ∉ U := fun hxU => h (mem_filter.mp hxU).2
      rw [if_neg h] at he
      rwa [if_neg hxU]

#print axioms noP_eight_tight_leaf_companion
end Erdos151.Order67.ThirteenHighThirteen
