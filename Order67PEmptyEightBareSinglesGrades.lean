import Order67PEmptyEightBareSinglesSingleTerminal
import Order67PEmptyEightBareSinglesSaturation

/-! Bare degree nine and seven spokes at every nonhub centre. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_bare_singles_centre_grades
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬Bare G u v) →
    a ∈ X → b ∈ X → Bare G a b → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ p ∈ X, p ≠ a → p ≠ b → bareContacts G U p = 2) →
    ∀ p ∈ X, bareDegree G p = 9 ∧ spokes G H p = 7 := by
  intro U X hOne hNo ha hb hab ha1 hb1 hDouble
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hX8 (p : Fin 67) (hp : p ∈ X) : spokes G H p ≠ 8 :=
    fun he => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,he⟩)
  have hRoot (p : Fin 67) (hp : 0 < bareContacts G U p) : ∃ u ∈ U, Bare G u p := by
    obtain ⟨u,hu⟩ := card_pos.mp hp
    exact ⟨u,(mem_filter.mp hu).1,hSym (mem_filter.mp hu).2⟩
  obtain ⟨d,hd,hda⟩ := hRoot a (by omega)
  obtain ⟨e,he,heb⟩ := hRoot b (by omega)
  have hCaps := noP_eight_mixed_grade_caps hG hNo14 hH hLow hSpokes hAlpha hP hCount
    (mem_filter.mp hd).1 (mem_filter.mp hd).2 (mem_sdiff.mp ha).1 (hX8 a ha) hda.1
  have hFive {p u : Fin 67} {J : Finset (Fin 67)} (hp : p ∈ J ∩ X)
      (hn : J.card = 12) (ht : (J ∩ H).card = 7) (h5 : (J ∩ U).card = 5)
      (hBudget : (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
          2 * (J ∩ U).card)
      (hRaw : 88 ≤ ∑ x ∈ J, bareDegree G x) : bareDegree G p = 9 ∧ spokes G H p = 7 := by
    have hDef := (noP_eight_mixed_five_saturates h5 hBudget).1
    obtain ⟨hpJ,hpX⟩ := mem_inter.mp hp
    obtain ⟨h9,h7⟩ := noP_eight_mixed_five_selected_high_grades hLow hSpokes hCaps.2
      hn ht hRaw hDef p (mem_inter.mpr ⟨hpJ,(mem_sdiff.mp hpX).1⟩)
    exact ⟨h9,h7 (hX8 p hpX)⟩
  obtain ⟨A,_,haJ,_,haN,haT,_,haK,haB,_,haR⟩ :=
    zero_pair_bare_singles_root_width_five hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo ha hb hab ha1 hb1 hDouble hd hda
  obtain ⟨B,_,hbJ,_,hbN,hbT,_,hbK,hbB,_,hbR⟩ :=
    zero_pair_bare_singles_root_width_five hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo hb ha (hSym hab) hb1 ha1 (fun p hp hpb hpa => hDouble p hp hpa hpb) he heb
  have haG := hFive (mem_inter.mpr ⟨haJ,ha⟩) haN haT haK haB haR
  have hbG := hFive (mem_inter.mpr ⟨hbJ,hb⟩) hbN hbT hbK hbB hbR
  have hSingleRow (s t : Fin 67) (hsG : bareDegree G s = 9 ∧ spokes G H s = 7)
      (hs1 : bareContacts G U s = 1) (ht : t ∈ X) (hst : Bare G s t) :
      X.filter (Bare G s) = {t} := by
    have hh := bareContacts_partition (G := G) (I := univ) (H := H) s
    rw [univ_inter] at hh
    change spokes G H s + bareContacts G H s = bareDegree G s at hh
    have h' := bareContacts_partition (G := G) (I := H) (H := U) s
    rw [inter_eq_right.mpr (filter_subset _ _),hs1] at h'
    change bareContacts G X s + 1 = bareContacts G H s at h'
    have hc : (X.filter (Bare G s)).card = 1 := by
      change bareContacts G X s = 1
      omega
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨ht,hst⟩))
      (by rw [hc,card_singleton])).symm
  have haRow := hSingleRow a b haG ha1 hb hab
  have hbRow := hSingleRow b a hbG hb1 ha (hSym hab)
  intro p hp
  by_cases hpa : p = a
  · exact hpa.symm ▸ haG
  by_cases hpb : p = b
  · exact hpb.symm ▸ hbG
  have hp2 := hDouble p hp hpa hpb
  obtain ⟨u,hu,hup⟩ := hRoot p (by omega)
  obtain ⟨J,_,hpJ,_,hn,ht,_,hk,hBudget,_,hRaw⟩ :=
    noP_eight_bare_singles_leaf_low_cap hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hOne hNo ha hb hab ha1 hb1 hDouble u hu p hp hup
  have hpJX := mem_inter.mpr ⟨hpJ,hp⟩
  rcases hk with h5 | h6
  · exact hFive hpJX hn ht h5 hBudget hRaw
  have haMiss : ¬Bare G a p := by
    intro h
    have hm : p ∈ X.filter (Bare G a) := mem_filter.mpr ⟨hp,h⟩
    rw [haRow] at hm
    exact hpb (mem_singleton.mp hm)
  have hbMiss : ¬Bare G b p := by
    intro h
    have hm : p ∈ X.filter (Bare G b) := mem_filter.mpr ⟨hp,h⟩
    rw [hbRow] at hm
    exact hpa (mem_singleton.mp hm)
  have hc := zero_pair_bare_singles_double_k6_spokes hCount ht hu h6 hpJX ha hb hab.1.ne
    (fun h => hpa h.symm) (fun h => hpb h.symm) ha1 hb1 haMiss hbMiss hBudget
  have hpH := (mem_sdiff.mp hp).1
  have hb9 := hCaps.2 p hpH hc
  have hp7 := hSpokes p hpH
  have hp8 := hX8 p hp
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) p
  rw [inter_eq_right.mpr (filter_subset _ _),hp2] at hPart
  have hRaw' := bareContacts_partition (G := G) (I := univ) (H := H) p
  rw [univ_inter] at hRaw'
  change spokes G H p + bareContacts G H p = bareDegree G p at hRaw'
  omega

#print axioms noP_eight_bare_singles_centre_grades
end Erdos151.Order67.ThirteenHighThirteen
