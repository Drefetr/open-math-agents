import Order67PEmptySevenMixedSingletonShortage

/-! The isolate-free seven-hub mixed branch is impossible. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_isolate_free_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    (hNoIso : (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 0) :
    False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let B := X.filter fun x => bareContacts G U x = 1
  let S := U.filter fun x => 0 < bareContacts G B x
  let R := X.filter fun x => bareContacts G U x = 0
  have hU7 : U.card = 7 := hCount
  have hZ : (U.filter fun x => bareContacts G H x = 0).card = 0 := by
    have he : U.filter (fun x => bareContacts G H x = 0) =
        H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,and_assoc]
    rw [he,hNoIso]
  have hR1 : R.card = 1 := (noP_seven_mixed_isolate_free_profile hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hZ).1
  obtain ⟨r,hR⟩ := card_eq_one.mp hR1
  have hrR : r ∈ R := by rw [hR]; simp
  obtain ⟨hrX,hr0⟩ := mem_filter.mp hrR
  obtain ⟨_,hS3,_⟩ := noP_seven_mixed_two_double_low_contact_bound hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hNoIso
  change S.card = 3 at hS3
  obtain ⟨T,hTS,hT2,hCommon⟩ := noP_seven_mixed_zero_excess_common_singleton_pair
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoIso
  change T ⊆ S at hTS
  obtain ⟨w,hw⟩ := card_pos.mp (by rw [card_sdiff_of_subset hTS,hS3,hT2]; decide :
    0 < (S \ T).card)
  obtain ⟨hwS,hwT⟩ := mem_sdiff.mp hw
  obtain ⟨s,t,hst,hT⟩ := card_eq_two.mp hT2
  have hsT : s ∈ T := by rw [hT]; simp
  have htT : t ∈ T := by rw [hT]; simp
  have hsS := hTS hsT
  have htS := hTS htT
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hOwner (x : Fin 67) (hx : x ∈ S) : ∃ a ∈ B, Bare G x a := by
    obtain ⟨a,ha⟩ := card_pos.mp (mem_filter.mp hx).2
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hDifferent (x y a b : Fin 67) (hx : x ∈ U) (hy : y ∈ U) (hxy : x ≠ y)
      (ha : a ∈ B) (hxa : Bare G x a) (hyb : Bare G y b) : a ≠ b := by
    intro he
    subst b
    have hSub : ({x,y} : Finset (Fin 67)) ⊆ U.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨hx,hRev hxa⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hy,hRev hyb⟩))
    have hh := card_le_card hSub
    rw [card_pair hxy] at hh
    change 2 ≤ bareContacts G U a at hh
    have ha1 : bareContacts G U a = 1 := (mem_filter.mp ha).2
    omega
  obtain ⟨c,hc,hwc⟩ := hOwner w hwS
  obtain ⟨p,hp,hsp⟩ := hOwner s hsS
  obtain ⟨q,hq,htq⟩ := hOwner t htS
  obtain ⟨hcX,hc1⟩ := mem_filter.mp hc
  obtain ⟨hpX,hp1⟩ := mem_filter.mp hp
  obtain ⟨hqX,hq1⟩ := mem_filter.mp hq
  change bareContacts G U c = 1 at hc1
  change bareContacts G U p = 1 at hp1
  change bareContacts G U q = 1 at hq1
  change bareContacts G U r = 0 at hr0
  have hwU := (mem_filter.mp hwS).1
  have hsU := (mem_filter.mp hsS).1
  have htU := (mem_filter.mp htS).1
  have hcp := hDifferent w s c p hwU hsU (fun he => hwT (he ▸ hsT)) hc hwc hsp
  have hcq := hDifferent w t c q hwU htU (fun he => hwT (he ▸ htT)) hc hwc htq
  have hpq := hDifferent s t p q hsU htU hst hp hsp htq
  obtain ⟨J,_,_,hwJ,hk,_,_,hChoice⟩ := noP_seven_mixed_singleton_exception_row
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoIso w hwU c hcX hwc hc1
  have hSlots (K : Finset (Fin 67)) (hK : 5 ≤ (K ∩ U).card) :
      (U \ K).card ≤ 2 := by
    have hh := card_sdiff_add_card_inter U K
    rw [inter_comm U K,hU7] at hh
    omega
  have hExc := hChoice.resolve_left (fun hCap => by
    have hh := hCommon J hCap (hSlots J hk) ⟨w,mem_sdiff.mpr ⟨hwS,hwJ⟩⟩
    exact hwT (hh ▸ mem_sdiff.mpr ⟨hwU,hwJ⟩))
  obtain ⟨_,_,_,hRow⟩ := hExc
  change ∀ a ∈ X, a ≠ c → bareContacts G U a ≠ 2 → Bare G c a at hRow
  have hcr : Bare G c r := hRow r hrX (by intro he; subst r; omega) (by omega)
  have hcpB := hRow p hpX hcp.symm (by omega)
  have hcqB := hRow q hqX hcq.symm (by omega)
  have hpr : ¬ Bare G p r := fun h => hcpB.2 ⟨r,hcr.1.symm,h.1.symm⟩
  have hqr : ¬ Bare G q r := fun h => hcqB.2 ⟨r,hcr.1.symm,h.1.symm⟩
  obtain ⟨K,hK,hpK,hsK,hk,hwK,hBudget,hAlt⟩ := noP_seven_mixed_singleton_exception_row
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hNoIso s hsU p hpX hsp hp1
  have hCap := hAlt.resolve_right (fun h => by
    have hRowP := h.2.2.2
    change ∀ a ∈ X, a ≠ p → bareContacts G U a ≠ 2 → Bare G p a at hRowP
    exact hpr (hRowP r hrX (by intro he; subst r; omega) (by omega)))
  have hOK := hCommon K hCap (hSlots K hk) ⟨s,mem_sdiff.mpr ⟨hsS,hsK⟩⟩
  rw [hT] at hOK
  exact noP_seven_mixed_singleton_pair_shortage hG hNo14 hH hLow hSpokes hAlpha hP hCount
    s hsU t htU hst p hpX q hqX hpq hsp htq hq1 r hrX hR hpr hqr hK hpK hOK hwK hBudget

#print axioms noP_seven_mixed_isolate_free_impossible

open Classical in
theorem noP_seven_mixed_has_unique_isolate
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    (H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0)).card = 1 := by
  have hCap := (noP_seven_mixed_isolates_and_pairs hG hNo14 hH hLow hSpokes hAlpha hP hCount).1
  have he : (H.filter (fun y => spokes G H y = 8)).filter (fun y => bareContacts G H y = 0) =
      H.filter (fun y => spokes G H y = 8 ∧ bareContacts G H y = 0) := by
    ext x
    simp [and_assoc]
  rw [he] at hCap
  by_contra hn
  exact noP_seven_mixed_isolate_free_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount (by omega)

#print axioms noP_seven_mixed_has_unique_isolate

end Erdos151.Order67.ThirteenHighThirteen
