import Order67PEmptyEightBareSinglesK6Rows

/-! A grade-ten single center in a six-hub terminal spends excess on a high. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_eight_k6_single_ten_high_excess
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p t : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := J ∩ H
    (∀ u ∈ U, bareContacts G H u = 1) →
    (∀ u ∈ U, ∀ v ∈ U, ¬ Bare G u v) →
    u ∈ U → (J ∩ U).card = 6 → p ∈ J ∩ X → Bare G u p →
    bareDegree G p = 10 → spokes G H p ≤ 6 → bareContacts G U p = 1 →
    t ∈ X → bareContacts G U t = 1 →
    (∀ x ∈ X, x ≠ p → x ≠ t → bareContacts G U x = 2) →
    (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤ 2 →
    ∃ q ∈ X, 3 ≤ bareContacts G S q := by
  intro U X S hOne hNoPair hu hk hp hup hp10 hp6 hp1 htX ht1 hDouble hBudget
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨w,hw₁,hw₂⟩ => h.2 ⟨w,hw₂,hw₁⟩⟩
  let W := (H \ J).erase u
  let g := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  obtain ⟨hJX,hOmit,hδ,hRow⟩ := noP_eight_zero_pair_k6_rows hCount ht hk hp
  change J ∩ X = {p} at hJX
  change (U \ J).card = 2 at hOmit
  have hpX := (mem_inter.mp hp).2
  have hpJ := (mem_inter.mp hp).1
  have huO : u ∈ U \ J := mem_sdiff.mpr ⟨hu,fun h => hJ h hpJ hup.1.ne hup.1⟩
  obtain ⟨w,hwEq⟩ := card_eq_one.mp (show ((U \ J).erase u).card = 1 by
    rw [card_erase_of_mem huO,hOmit])
  obtain ⟨hwu,hwU,hwJ⟩ := (mem_erase.mp
    (show w ∈ (U \ J).erase u from hwEq.symm ▸ mem_singleton_self _)).imp_right mem_sdiff.mp
  have hOU : U \ J = {u,w} := by rw [←insert_erase huO,hwEq]
  obtain ⟨q,hq,hWRow,hwq⟩ := noP_eight_zero_pair_leaf_row (filter_subset _ _) hOne hNoPair hwU
  have hqp : q ≠ p := by
    intro he
    have hSub : ({u,w} : Finset (Fin 67)) ⊆ U.filter (Bare G p) :=
      insert_subset (mem_filter.mpr ⟨hu,hSym hup⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hwU,hSym (he ▸ hwq)⟩))
    have h := card_le_card hSub
    rw [card_pair hwu.symm] at h
    change 2 ≤ bareContacts G U p at h
    omega
  have hOutside (x : Fin 67) (hx : x ∈ X) (hxp : x ≠ p) : x ∈ W := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨fun he => hxU (he.symm ▸ hu),mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxJ
    have he : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,hx⟩
    rw [hJX] at he
    exact hxp (mem_singleton.mp he)
  have hqW := hOutside q hq hqp
  have hqJ := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hw0 : bareContacts G S w = 0 := by
    have hh : S.filter (Bare G w) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨⟨hxJ,hxH⟩,hwx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      have h : x ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hxH,hwx⟩
      rw [hWRow] at h
      exact hqJ ((mem_singleton.mp h) ▸ hxJ)
    simp [bareContacts,hh]
  have hwW : w ∈ W := mem_erase.mpr ⟨hwu,mem_sdiff.mpr ⟨(mem_filter.mp hwU).1,hwJ⟩⟩
  have hwG : g w = 1 := by simp [g,hwU,hw0]
  have hwBound := single_le_sum (s := W) (f := g) (fun _ _ => Nat.zero_le _) hwW
  change (∑ x ∈ S, (7 - spokes G H x)) = 7 - spokes G H p at hδ
  change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u + (∑ y ∈ W, g y) ≤ 2 at hBudget
  have hp6' : spokes G H p = 6 := by omega
  have hqw : q ≠ w := fun he => (mem_sdiff.mp hq).2 (he.symm ▸ hwU)
  have hPair : ({w,q} : Finset (Fin 67)) ⊆ W :=
    insert_subset hwW (singleton_subset_iff.mpr hqW)
  have hPairS := sum_le_sum_of_subset_of_nonneg (f := g) hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hqw.symm,hwG] at hPairS
  have hgq : g q = 2 - bareContacts G S q := by
    have hqNotU : q ∉ U := (mem_sdiff.mp hq).2
    simp [g, hqNotU]
  have hqCross : 2 ≤ bareContacts G S q := by omega
  have hqU : bareContacts G (J ∩ U) q + 1 ≤ bareContacts G U q := by
    have hw : w ∈ U.filter (Bare G q) := mem_filter.mpr ⟨hwU,hSym hwq⟩
    have hSub : (J ∩ U).filter (Bare G q) ⊆ (U.filter (Bare G q)).erase w := by
      intro x hx
      obtain ⟨⟨hxJ,hxU⟩,hqx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
      exact mem_erase.mpr ⟨fun he => hwJ (he ▸ hxJ),mem_filter.mpr ⟨hxU,hqx⟩⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hw] at hh
    change bareContacts G (J ∩ U) q ≤ bareContacts G U q - 1 at hh
    have hh' : 0 < bareContacts G U q := card_pos.mpr ⟨w,hw⟩
    omega
  have hqt : q ≠ t := by
    intro he
    have hq1 : bareContacts G U q = 1 := he.symm ▸ ht1
    have hh := hRow q
    change bareContacts G S q = (if Bare G q p then 1 else 0) + bareContacts G (J ∩ U) q at hh
    by_cases h : Bare G q p <;> simp [h] at hh <;> omega
  have hpX3 : bareContacts G X p = 3 := by
    obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he] at hh
    have h := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr (filter_subset _ _),hp1] at h
    change bareContacts G X p + 1 = bareContacts G H p at h
    omega
  have hNew : ∃ r ∈ X, r ≠ q ∧ r ≠ t ∧ Bare G p r := by
    by_contra! hn
    have hSub : X.filter (Bare G p) ⊆ {q,t} := by
      intro x hx
      obtain ⟨hxX,hpx⟩ := mem_filter.mp hx
      by_cases hxq : x = q
      · exact mem_insert.mpr (Or.inl hxq)
      · by_cases hxt : x = t
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hxt))
        · exact (hn x hxX hxq hxt hpx).elim
    have hh := card_le_card hSub
    rw [card_pair hqt] at hh
    change bareContacts G X p ≤ 2 at hh
    omega
  obtain ⟨r,hr,hrq,hrt,hpr⟩ := hNew
  have hr2 := hDouble r hr hpr.1.ne.symm hrt
  have hSub : U.filter (Bare G r) ⊆ S.filter (Bare G r) := by
    intro x hx
    obtain ⟨hxU,hrx⟩ := mem_filter.mp hx
    have hxJ : x ∈ J := by
      by_contra hn
      have hh : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hn⟩
      rw [hOU] at hh
      rcases mem_insert.mp hh with he | he
      · have h : r ∈ H.filter (Bare G u) := mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hSym (he ▸ hrx)⟩
        have hSub : ({p,r} : Finset (Fin 67)) ⊆ H.filter (Bare G u) :=
          insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hpX).1,hup⟩) (singleton_subset_iff.mpr h)
        have hh := card_le_card hSub
        rw [card_pair hpr.1.ne] at hh
        change 2 ≤ bareContacts G H u at hh
        have := hOne u hu
        omega
      · have h : r ∈ H.filter (Bare G w) :=
          mem_filter.mpr ⟨(mem_sdiff.mp hr).1,hSym ((mem_singleton.mp he) ▸ hrx)⟩
        rw [hWRow] at h
        exact hrq (mem_singleton.mp h)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩,hrx⟩
  have hh := card_le_card (insert_subset (mem_filter.mpr ⟨mem_inter.mpr
    ⟨hpJ,(mem_sdiff.mp hpX).1⟩,hSym hpr⟩) hSub)
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hpX).2 (mem_filter.mp h).1),
    show (U.filter (Bare G r)).card = 2 from hr2] at hh
  exact ⟨r,hr,hh⟩

#print axioms noP_eight_k6_single_ten_high_excess
end Erdos151.Order67.ThirteenHighThirteen
