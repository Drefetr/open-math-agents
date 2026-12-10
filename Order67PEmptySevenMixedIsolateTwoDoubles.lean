import Order67PEmptySevenMixedIsolateOneDouble

/-! Common inactive companion for two double centers in the exceptional seven-hub case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem pair_contacts_eq_two {G : SimpleGraph (Fin 67)} {p q y : Fin 67}
    (_hne : p ≠ q) (h : bareContacts G ({p,q} : Finset (Fin 67)) y = 2) :
    Bare G y p ∧ Bare G y q := by
  change (({p,q} : Finset (Fin 67)).filter (Bare G y)).card = 2 at h
  by_cases hp : Bare G y p <;> by_cases hq : Bare G y q <;>
    simp_all [filter_insert, filter_singleton]

open Classical in
theorem noP_seven_mixed_isolate_two_doubles_common_companion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ p ∈ X, bareContacts G U p = 2 →
    ∀ d ∈ X, bareContacts G U d = 2 →
    ∀ s ∈ X, bareContacts G U s = 1 →
    ∀ t ∈ X, bareContacts G U t = 1 → s ≠ t →
    ∃ q ∈ X, bareContacts G U q = 0 ∧ bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      (¬ G.Adj p q ∧ ∀ y ∈ X \ ({p,q} : Finset (Fin 67)),
        bareContacts G ({p,q} : Finset (Fin 67)) y + bareContacts G U y = 2) ∧
      (¬ G.Adj d q ∧ ∀ y ∈ X \ ({d,q} : Finset (Fin 67)),
        bareContacts G ({d,q} : Finset (Fin 67)) y + bareContacts G U y = 2) := by
  intro U X z hz hz0 p hp hp2 d hd hd2 s hs hs1 t ht ht1 hst
  obtain ⟨hp10,hp6,q,hq,hpq,hpAdj,hq0,hq9,hq7,hpCross⟩ :=
    noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
      hCount z hz hz0 p hp hp2
  obtain ⟨_,_,r,hr,hdr,hdAdj,hr0,_,_,hdCross⟩ :=
    noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
      hCount z hz hz0 d hd hd2
  refine ⟨q,hq,hq0,hq9,hq7,⟨hpAdj,hpCross⟩,?_⟩
  by_cases hqr : q = r
  · exact hqr.symm ▸ ⟨hdAdj,hdCross⟩
  exfalso
  change bareContacts G U q = 0 at hq0
  change bareContacts G U r = 0 at hr0
  change bareContacts G U p = 2 at hp2
  change bareContacts G U d = 2 at hd2
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hqCross := hdCross q (mem_sdiff.mpr ⟨hq,fun he => by
    rcases mem_insert.mp he with he | he
    · exact (by decide : (0 : ℕ) ≠ 2) (hq0.symm.trans (he.symm ▸ hd2))
    · exact hqr (mem_singleton.mp he)⟩)
  have hrCross := hpCross r (mem_sdiff.mpr ⟨hr,fun he => by
    rcases mem_insert.mp he with he | he
    · exact (by decide : (0 : ℕ) ≠ 2) (hr0.symm.trans (he.symm ▸ hp2))
    · exact hqr (mem_singleton.mp he).symm⟩)
  change bareContacts G {d,r} q + bareContacts G U q = 2 at hqCross
  change bareContacts G {p,q} r + bareContacts G U r = 2 at hrCross
  have hqTw := pair_contacts_eq_two hdr (show bareContacts G {d,r} q = 2 by omega)
  have hrTw := pair_contacts_eq_two hpq (show bareContacts G {p,q} r = 2 by omega)
  have hXH : X ⊆ H := sdiff_subset
  have hqRow : H.filter (Bare G q) = {d,r} := by
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) q
    refine (eq_of_subset_of_card_le (fun x hx => ?_) ?_).symm
    · rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hXH hd,hqTw.1⟩
      · obtain rfl := mem_singleton.mp hx
        exact mem_filter.mpr ⟨hXH hr,hqTw.2⟩
    · change bareContacts G H q ≤ ({d,r} : Finset (Fin 67)).card
      rw [card_pair hdr]
      omega
  have hSingle (y : Fin 67) (hy : y ∈ X) (hy1 : bareContacts G U y = 1) :
      Bare G p y := by
    have hyp : y ≠ p := fun he => (by decide : (1 : ℕ) ≠ 2)
      (hy1.symm.trans (he.symm ▸ hp2))
    have hyq : y ≠ q := fun he => (by decide : (1 : ℕ) ≠ 0)
      (hy1.symm.trans (he.symm ▸ hq0))
    have hyCross := hpCross y (mem_sdiff.mpr ⟨hy,by simp [hyp,hyq]⟩)
    change bareContacts G {p,q} y + bareContacts G U y = 2 at hyCross
    have hyNoQ : ¬ Bare G y q := fun hyqBare => by
      have hh : y ∈ H.filter (Bare G q) := mem_filter.mpr ⟨hXH hy,hRev hyqBare⟩
      rw [hqRow] at hh
      rcases mem_insert.mp hh with he | he
      · exact (by decide : (1 : ℕ) ≠ 2) (hy1.symm.trans (he.symm ▸ hd2))
      · exact (by decide : (1 : ℕ) ≠ 0) (hy1.symm.trans ((mem_singleton.mp he).symm ▸ hr0))
    have hPos : 0 < bareContacts G ({p,q} : Finset (Fin 67)) y := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hxP,hyx⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxP with rfl | he
    · exact hRev hyx
    · exact False.elim (hyNoQ ((mem_singleton.mp he) ▸ hyx))
  have hsr : s ≠ r := fun he => (by decide : (1 : ℕ) ≠ 0)
    (hs1.symm.trans (he.symm ▸ hr0))
  have htr : t ≠ r := fun he => (by decide : (1 : ℕ) ≠ 0)
    (ht1.symm.trans (he.symm ▸ hr0))
  have hSub : ({r,s,t} : Finset (Fin 67)) ⊆ X.filter (Bare G p) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hr,hRev hrTw.1⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hs,hSingle _ hs hs1⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨ht,hSingle _ ht ht1⟩
  have hThree := card_le_card hSub
  rw [card_insert_of_notMem (by simp [hsr.symm,htr.symm]),card_pair hst] at hThree
  change 2 + 1 ≤ bareContacts G X p at hThree
  have hUH : U ⊆ H := filter_subset _ _
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) p
  rw [inter_eq_right.mpr hUH] at hPart
  change bareContacts G X p + bareContacts G U p = bareContacts G H p at hPart
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  omega

#print axioms noP_seven_mixed_isolate_two_doubles_common_companion


open Classical in
theorem noP_seven_mixed_isolate_double_two_singles_two_inactives_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ p ∈ X, bareContacts G U p = 2 →
    ∀ s ∈ X, bareContacts G U s = 1 →
    ∀ t ∈ X, bareContacts G U t = 1 → s ≠ t →
    2 ≤ (X.filter (fun y => bareContacts G U y = 0)).card → False := by
  intro U X z hz hz0 p hp hp2 s hs hs1 t ht ht1 hst hR
  obtain ⟨_,_,q,hq,hpq,_,hq0,hq9,hq7,hCross⟩ :=
    noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
      hCount z hz hz0 p hp hp2
  change bareContacts G U q = 0 at hq0
  let R := X.filter (fun y => bareContacts G U y = 0)
  have hqR : q ∈ R := mem_filter.mpr ⟨hq,hq0⟩
  have hRpos : 0 < (R.erase q).card := by
    rw [card_erase_of_mem hqR]
    change 2 ≤ R.card at hR
    omega
  obtain ⟨r,hr⟩ := card_pos.mp hRpos
  obtain ⟨hrq,hrR⟩ := mem_erase.mp hr
  obtain ⟨hrX,hr0⟩ := mem_filter.mp hrR
  have hrp : r ≠ p := fun he => (by decide : (0 : ℕ) ≠ 2)
    (hr0.symm.trans (he.symm ▸ hp2))
  have hrCross := hCross r (mem_sdiff.mpr ⟨hrX,by simp [hrp,hrq]⟩)
  change bareContacts G {p,q} r + bareContacts G U r = 2 at hrCross
  have hrqBare := (pair_contacts_eq_two hpq (show bareContacts G {p,q} r = 2 by omega)).2
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hClose (y : Fin 67) (hy : y ∈ X) (hy1 : bareContacts G U y = 1)
      (hyNo : ¬ Bare G y q) : False := by
    have hyp : y ≠ p := fun he => (by decide : (1 : ℕ) ≠ 2)
      (hy1.symm.trans (he.symm ▸ hp2))
    have hyq : y ≠ q := fun he => (by decide : (1 : ℕ) ≠ 0)
      (hy1.symm.trans (he.symm ▸ hq0))
    have hyCross := hCross y (mem_sdiff.mpr ⟨hy,by simp [hyp,hyq]⟩)
    change bareContacts G {p,q} y + bareContacts G U y = 2 at hyCross
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G {p,q} y by omega)
    obtain ⟨hxP,hyx⟩ := mem_filter.mp hx
    rcases mem_insert.mp hxP with rfl | he
    · exact noP_seven_mixed_isolate_singleton_double_inactive_impossible hG hNo14 hH
        hLow hSpokes hAlpha hP hCount z hz hz0 x hp hp2 q hq hq0 y hy hy1 hyx hyNo
    · exact hyNo ((mem_singleton.mp he) ▸ hyx)
  by_cases hsq : Bare G s q
  swap
  · exact hClose s hs hs1 hsq
  by_cases htq : Bare G t q
  swap
  · exact hClose t ht ht1 htq
  have hsr : s ≠ r := fun he => (by decide : (1 : ℕ) ≠ 0)
    (hs1.symm.trans (he.symm ▸ hr0))
  have htr : t ≠ r := fun he => (by decide : (1 : ℕ) ≠ 0)
    (ht1.symm.trans (he.symm ▸ hr0))
  have hXH : X ⊆ H := sdiff_subset
  have hSub : ({r,s,t} : Finset (Fin 67)) ⊆ H.filter (Bare G q) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hXH hrX,hRev hrqBare⟩
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hXH hs,hRev hsq⟩
    · obtain rfl := mem_singleton.mp hx
      exact mem_filter.mpr ⟨hXH ht,hRev htq⟩
  have hThree := card_le_card hSub
  rw [card_insert_of_notMem (by simp [hsr.symm,htr.symm]),card_pair hst] at hThree
  change 2 + 1 ≤ bareContacts G H q at hThree
  obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) q
  omega

#print axioms noP_seven_mixed_isolate_double_two_singles_two_inactives_impossible
end Erdos151.Order67.ThirteenHighThirteen
