import Order67PEmptySevenMixedIsolateTerminal

/-! Singleton contacts in the exceptional seven-hub profile with one double. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_isolate_one_double_single_contact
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
    (X.filter (fun y => bareContacts G U y = 1)).card = 4 →
    ∃ q ∈ X, p ≠ q ∧ bareContacts G U q = 0 ∧
      ∃ s ∈ X, bareContacts G U s = 1 ∧ Bare G s p ∧ ¬ Bare G s q := by
  intro U X z hz hz0 p hp hp2 hFour
  obtain ⟨hp10,hp6,q,hq,hpq,hNotAdj,hq0,_,_,hCross⟩ :=
    noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
      hCount z hz hz0 p hp hp2
  have hUH : U ⊆ H := filter_subset _ _
  have hX : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH, hH, show U.card = 7 from hCount]
  let PQ : Finset (Fin 67) := {p,q}
  have hPQ : PQ ⊆ X := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · obtain rfl := mem_singleton.mp hx
      exact hq
  have hEq : X.filter (fun y => bareContacts G U y = 1) = X \ PQ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyX,hy1⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨hyX,fun h => ?_⟩
      rcases mem_insert.mp h with he | he
      · exact (by decide : (2 : ℕ) ≠ 1) (hp2.symm.trans (he ▸ hy1))
      · have ey := mem_singleton.mp he
        exact (by decide : (0 : ℕ) ≠ 1) (hq0.symm.trans (ey ▸ hy1))
    · rw [card_sdiff_of_subset hPQ, hX, hFour]
      simp [PQ,hpq]
  obtain ⟨hCut,hCutEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) p
  rw [inter_eq_right.mpr hUH] at hPart
  change bareContacts G X p + bareContacts G U p = bareContacts G H p at hPart
  have hPos : 0 < bareContacts G X p := by omega
  obtain ⟨s,hs⟩ := card_pos.mp hPos
  obtain ⟨hsX,hps⟩ := mem_filter.mp hs
  have hsOut : s ∈ X \ PQ := by
    refine mem_sdiff.mpr ⟨hsX,fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h
    · exact hps.1.ne rfl
    · obtain rfl := mem_singleton.mp h
      exact hNotAdj hps.1
  have hs1 := (mem_filter.mp (hEq.symm ▸ hsOut)).2
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨c,hcs,hcp⟩ => hps.2 ⟨c,hcp,hcs⟩⟩
  refine ⟨q,hq,hpq,hq0,s,hsX,hs1,hsp,fun hsq => ?_⟩
  have hBoth : PQ.filter (Bare G s) = PQ := by
    apply filter_eq_self.mpr
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hsp
    · obtain rfl := mem_singleton.mp hy
      exact hsq
  have hTwo : bareContacts G PQ s = 2 := by
    change (PQ.filter (Bare G s)).card = 2
    rw [hBoth]
    simp [PQ,hpq]
  have hCrossS := hCross s hsOut
  change bareContacts G PQ s + bareContacts G U s = 2 at hCrossS
  omega

#print axioms noP_seven_mixed_isolate_one_double_single_contact

open Classical in
/-- Selecting both leaves and a neighboring singleton exceeds the double's contact cap. -/
theorem noP_seven_mixed_isolate_single_terminal_omissions
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ u ∈ U, ∀ s ∈ X, Bare G u s →
    ∀ p ∈ X, bareContacts G U p = 2 → Bare G s p →
    ∀ J : Finset (Fin 67), s ∈ J → u ∉ J →
      (∀ a ≠ u, bareContacts G J a ≤ 2) →
      (6 ≤ (J ∩ U).card ∨ ((J ∩ U).card = 5 ∧ z ∉ J)) → False := by
  intro U X z hz hz0 u hu s hs hus p hp hp2 hsp J hsJ huJ hCap hCases
  have hUH : U ⊆ H := filter_subset _ _
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hpu : ¬ Bare G p u := fun h =>
    hsp.1.ne (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
      hSpokes hAlpha hP (hUH hu) (mem_filter.mp hu).2 (mem_sdiff.mp hs).1 hus
      p (mem_sdiff.mp hp).1 h.1.symm).symm
  have hpz : ¬ Bare G p z := fun h => by
    have hh : 0 < bareContacts G H z := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hRev h⟩⟩
    omega
  have huz : u ≠ z := fun he => by
    have hh : 0 < bareContacts G H z := card_pos.mpr
      ⟨s,mem_filter.mpr ⟨(mem_sdiff.mp hs).1,he ▸ hus⟩⟩
    omega
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 7 from hCount] at hPart
  have huOut : u ∈ U \ J := mem_sdiff.mpr ⟨hu,huJ⟩
  have hOut : U \ J ⊆ ({u,z} : Finset (Fin 67)) := by
    rcases hCases with h6 | ⟨h5,hzJ⟩
    · have hEq : ({u} : Finset (Fin 67)) = U \ J :=
        eq_of_subset_of_card_le (singleton_subset_iff.mpr huOut) (by simpa using
          (show (U \ J).card ≤ 1 by omega))
      intro x hx
      rw [← hEq] at hx
      obtain rfl := mem_singleton.mp hx
      simp
    · have hEq : ({u,z} : Finset (Fin 67)) = U \ J := by
        apply eq_of_subset_of_card_le
        · intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · exact huOut
          · obtain rfl := mem_singleton.mp hx
            exact mem_sdiff.mpr ⟨hz,hzJ⟩
        · simpa [huz] using (show (U \ J).card ≤ 2 by omega)
      exact hEq.ge
  have hSub : insert s (U.filter (Bare G p)) ⊆ J.filter (Bare G p) := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hsJ,hRev hsp⟩
    · obtain ⟨hxU,hpx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨?_,hpx⟩
      by_contra hxJ
      rcases mem_insert.mp (hOut (mem_sdiff.mpr ⟨hxU,hxJ⟩)) with rfl | he
      · exact hpu hpx
      · obtain rfl := mem_singleton.mp he
        exact hpz hpx
  have hNot : s ∉ U.filter (Bare G p) := fun h => (mem_sdiff.mp hs).2 (mem_filter.mp h).1
  have hThree := card_le_card hSub
  rw [card_insert_of_notMem hNot] at hThree
  change bareContacts G U p + 1 ≤ bareContacts G J p at hThree
  have hBound := hCap p (fun he => (mem_sdiff.mp hp).2 (he.symm ▸ hu))
  omega

#print axioms noP_seven_mixed_isolate_single_terminal_omissions


open Classical in
theorem noP_seven_mixed_isolate_singleton_double_inactive_impossible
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
    ∀ q ∈ X, bareContacts G U q = 0 →
    ∀ s ∈ X, bareContacts G U s = 1 → Bare G s p → ¬ Bare G s q → False := by
  intro U X z hz hz0 p hp hp2 q hq hq0 s hs hs1 hsp hsq
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  change bareContacts G U s = 1 at hs1
  have hsPos : 0 < bareContacts G U s := by omega
  obtain ⟨u,hu⟩ := card_pos.mp hsPos
  obtain ⟨huU,hsu⟩ := mem_filter.mp hu
  obtain ⟨J,_,_,hsJ,huJ,_,_,_,_,hCap,hCases⟩ :=
    noP_seven_mixed_isolate_terminal_profile hG hNo14 hH hLow hSpokes
      hAlpha hP hCount z hz hz0 u huU s hs (hRev hsu)
  rcases hCases with ⟨h6,_⟩ | ⟨h5,hzJ,_⟩ | ⟨h5,_,a,b,hab,hAB,_,_,_,_,hExact,hMin⟩
  · exact noP_seven_mixed_isolate_single_terminal_omissions hG hNo14 hH hLow
      hSpokes hAlpha hP hCount z hz hz0 u huU s hs (hRev hsu) p hp hp2 hsp
      J hsJ huJ hCap (Or.inl (Nat.le_of_eq h6.symm))
  · exact noP_seven_mixed_isolate_single_terminal_omissions hG hNo14 hH hLow
      hSpokes hAlpha hP hCount z hz hz0 u huU s hs (hRev hsu) p hp hp2 hsp
      J hsJ huJ hCap (Or.inr ⟨h5,hzJ⟩)
  have hUH : U ⊆ H := filter_subset _ _
  have hsXJ : s ∈ J ∩ X := mem_inter.mpr ⟨hsJ,hs⟩
  have hSX : (J ∩ X).card = 2 := by rw [hAB]; simp [hab]
  have hqEmpty : U.filter (Bare G q) = ∅ := card_eq_zero.mp hq0
  have hsOnly : U.filter (Bare G s) = {u} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu) (by rw [card_singleton]; exact hs1.le)).symm
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 7 from hCount] at hPart
  have huOut : u ∈ U \ J := mem_sdiff.mpr ⟨huU,huJ⟩
  have hErase : ((U \ J).erase u).card = 1 := by
    rw [card_erase_of_mem huOut]
    change (J ∩ U).card = 5 at h5
    omega
  have hqJ : q ∉ J := by
    intro hqJ
    have hsqNe : s ≠ q := fun he => (by decide : (1 : ℕ) ≠ 0) (hs1.symm.trans (he.symm ▸ hq0))
    have hPair : ({s,q} : Finset (Fin 67)) = J ∩ X := by
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hsXJ
        · obtain rfl := mem_singleton.mp hx
          exact mem_inter.mpr ⟨hqJ,hq⟩
      · simp [hSX,hsqNe]
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < ((U \ J).erase u).card by omega)
    obtain ⟨hwu,hwOut⟩ := mem_erase.mp hw
    have hwU := (mem_sdiff.mp hwOut).1
    have hPos := hMin w hw
    obtain ⟨x,hx⟩ := card_pos.mp hPos
    obtain ⟨hxJH,hwx⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
    by_cases hxU : x ∈ U
    · exact noP_seven_mixed_no_internal_bare_pair hG hNo14 hH hLow hSpokes hAlpha hP
        hCount (hUH hwU) (mem_filter.mp hwU).2 hxH (mem_filter.mp hxU).2 hwx
    have hxPair : x ∈ ({s,q} : Finset (Fin 67)) := hPair.symm ▸
      mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
    rcases mem_insert.mp hxPair with rfl | hx
    · have hh : w ∈ U.filter (Bare G x) := mem_filter.mpr ⟨hwU,hRev hwx⟩
      rw [hsOnly] at hh
      exact hwu (mem_singleton.mp hh)
    · obtain rfl := mem_singleton.mp hx
      have hh : w ∈ U.filter (Bare G x) := mem_filter.mpr ⟨hwU,hRev hwx⟩
      simp [hqEmpty] at hh
  have hSub : (J ∩ H).filter (Bare G q) ⊆ (J ∩ X).erase s := by
    intro x hx
    obtain ⟨hxJH,hqx⟩ := mem_filter.mp hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxJH
    refine mem_erase.mpr ⟨fun he => hsq (he ▸ hRev hqx),mem_inter.mpr ⟨hxJ,?_⟩⟩
    refine mem_sdiff.mpr ⟨hxH,fun hxU => ?_⟩
    have hh : x ∈ U.filter (Bare G q) := mem_filter.mpr ⟨hxU,hqx⟩
    simp [hqEmpty] at hh
  have hBound := card_le_card hSub
  rw [card_erase_of_mem hsXJ,hSX] at hBound
  change bareContacts G (J ∩ H) q ≤ 2 - 1 at hBound
  have hTwo := hExact q (mem_sdiff.mpr ⟨hq,hqJ⟩)
  omega

open Classical in
theorem noP_seven_mixed_isolate_one_double_impossible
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
    (X.filter (fun y => bareContacts G U y = 1)).card = 4 → False := by
  intro U X z hz hz0 p hp hp2 hFour
  obtain ⟨q,hq,_,hq0,s,hs,hs1,hsp,hsq⟩ :=
    noP_seven_mixed_isolate_one_double_single_contact hG hNo14 hH hLow hSpokes
      hAlpha hP hCount z hz hz0 p hp hp2 hFour
  exact noP_seven_mixed_isolate_singleton_double_inactive_impossible hG hNo14 hH hLow
    hSpokes hAlpha hP hCount z hz hz0 p hp hp2 q hq hq0 s hs hs1 hsp hsq
#print axioms noP_seven_mixed_isolate_one_double_impossible
end Erdos151.Order67.ThirteenHighThirteen
