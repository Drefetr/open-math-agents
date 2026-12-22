import Order67PEmptySevenMixedIsolateTerminal

/-! Common inactive companion in the exceptional (2,2,2,0,0,0) case. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_isolate_three_inactive_common_companion
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let R := X.filter fun y => bareContacts G U y = 0
    let A := X.filter fun y => bareContacts G U y = 2
    ∀ z ∈ U, bareContacts G H z = 0 → R.card = 3 → A.Nonempty →
    ∃ q ∈ R, bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      (∀ p ∈ A, bareDegree G p = 10 ∧ spokes G H p = 6 ∧ ¬ G.Adj p q ∧
        ∀ r ∈ R.erase q, Bare G p r ∧ Bare G q r) := by
  intro U X R A z hz hz0 hR3 hA
  have hPair (p q r : Fin 67) (hpq : p ≠ q)
      (h : bareContacts G ({p,q} : Finset (Fin 67)) r = 2) :
      Bare G p r ∧ Bare G q r := by
    let F := ({p,q} : Finset (Fin 67)).filter (Bare G r)
    have hEq : F = {p,q} := eq_of_subset_of_card_le (filter_subset _ _)
      (by rw [card_pair hpq]; exact h.ge)
    have hp : p ∈ F := by rw [hEq]; simp
    have hq : q ∈ F := by rw [hEq]; simp
    exact ⟨⟨(mem_filter.mp hp).2.1.symm,
      fun ⟨c,hcp,hcr⟩ => (mem_filter.mp hp).2.2 ⟨c,hcr,hcp⟩⟩,
      ⟨(mem_filter.mp hq).2.1.symm,fun ⟨c,hcq,hcr⟩ => (mem_filter.mp hq).2.2 ⟨c,hcr,hcq⟩⟩⟩
  have hTerm (p : Fin 67) (hp : p ∈ A) :
      bareDegree G p = 10 ∧ spokes G H p = 6 ∧
      ∃ q ∈ R, ¬ G.Adj p q ∧ bareDegree G q = 9 ∧ spokes G H q = 7 ∧
        ∀ r ∈ R.erase q, Bare G p r ∧ Bare G q r := by
    obtain ⟨hpX,hp2⟩ := mem_filter.mp hp
    obtain ⟨hp10,hp6,q,hqX,hpq,hNot,hq0,hq9,hq7,hCross⟩ :=
      noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
        hCount z hz hz0 p hpX hp2
    refine ⟨hp10,hp6,q,mem_filter.mpr ⟨hqX,hq0⟩,hNot,hq9,hq7,?_⟩
    intro r hr
    obtain ⟨hrq,hrR⟩ := mem_erase.mp hr
    obtain ⟨hrX,hr0⟩ := mem_filter.mp hrR
    have hrp : r ≠ p := fun e => by subst r; omega
    have hrOut : r ∈ X \ ({p,q} : Finset (Fin 67)) := mem_sdiff.mpr ⟨hrX,by simp [hrp,hrq]⟩
    have hh := hCross r hrOut
    change bareContacts G ({p,q} : Finset (Fin 67)) r + bareContacts G U r = 2 at hh
    exact hPair p q r hpq (by omega)
  obtain ⟨p,hp⟩ := hA
  obtain ⟨_,_,q,hq,_,hq9,hq7,hqEdges⟩ := hTerm p hp
  refine ⟨q,hq,hq9,hq7,?_⟩
  intro a ha
  obtain ⟨ha10,ha6,b,hb,hab,_,_,hbEdges⟩ := hTerm a ha
  have he : b = q := by
    by_contra hbq
    have hSub : ({b,q} : Finset (Fin 67)) ⊆ R := insert_subset hb (singleton_subset_iff.mpr hq)
    obtain ⟨r,hr⟩ := card_pos.mp (by
      rw [card_sdiff_of_subset hSub,card_pair hbq,hR3]; decide :
      0 < (R \ ({b,q} : Finset (Fin 67))).card)
    obtain ⟨hrR,hrOut⟩ := mem_sdiff.mp hr
    have hrb : r ≠ b := fun h => hrOut (h ▸ mem_insert_self b {q})
    have hrq : r ≠ q := by
      intro he
      subst r
      exact hrOut (by simp)
    have hqb := (hqEdges b (mem_erase.mpr ⟨hbq,hb⟩)).2
    have hqr := (hqEdges r (mem_erase.mpr ⟨hrq,hrR⟩)).2
    have hbr := (hbEdges r (mem_erase.mpr ⟨hrb,hrR⟩)).2
    exact hqb.2 ⟨r,hqr.1.symm,hbr.1.symm⟩
  subst b
  exact ⟨ha10,ha6,hab,hbEdges⟩

#print axioms noP_seven_mixed_isolate_three_inactive_common_companion

open Classical in
theorem noP_seven_mixed_isolate_three_double_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let R := X.filter fun y => bareContacts G U y = 0
    let A := X.filter fun y => bareContacts G U y = 2
    ∀ z ∈ U, bareContacts G H z = 0 → R.card = 3 → A.card = 3 →
    ∃ q ∈ R, bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      (∀ p ∈ A, bareDegree G p = 10 ∧ spokes G H p = 6 ∧
        H.filter (Bare G p) = U.filter (Bare G p) ∪ R.erase q) ∧
      (∀ r ∈ R.erase q, H.filter (Bare G r) = insert q A ∧
        bareDegree G r ≤ 9 ∧ spokes G H r ≤ 5) := by
  intro U X R A z hz hz0 hR3 hA3
  have hUH : U ⊆ H := filter_subset _ _
  have hXH : X ⊆ H := sdiff_subset
  have hRX : R ⊆ X := filter_subset _ _
  have hAX : A ⊆ X := filter_subset _ _
  have hU7 : U.card = 7 := hCount
  have hX6 : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH,hH,hU7]
  have hAR : Disjoint A R := Finset.disjoint_left.mpr fun x hx hy => by
    have hx2 : bareContacts G U x = 2 := (mem_filter.mp hx).2
    have hy0 : bareContacts G U x = 0 := (mem_filter.mp hy).2
    omega
  have hCover : A ∪ R = X := eq_of_subset_of_card_le (union_subset hAX hRX) (by
    rw [card_union_of_disjoint hAR,hA3,hR3,hX6])
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hA : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨q,hq,hq9,hq7,hCross⟩ := noP_seven_mixed_isolate_three_inactive_common_companion
    hG hNo14 hH hLow hSpokes hAlpha hP hCount z hz hz0 hR3 hA
  have hEdge : ∃ u ∈ U, ∃ p ∈ X, Bare G u p :=
    noP_seven_forced_bare_mixed hG hNo14 hH hLow hSpokes hAlpha hP hCount
  obtain ⟨u,hu,p,hp,hup⟩ := hEdge
  have hpH := hXH hp
  have hp8 : spokes G H p ≠ 8 := fun he => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨hpH,he⟩)
  refine ⟨q,hq,hq9,hq7,?_,?_⟩
  · intro a ha
    obtain ⟨ha10,ha6,_,haCross⟩ := hCross a ha
    refine ⟨ha10,ha6,?_⟩
    have hDis : Disjoint (U.filter (Bare G a)) (R.erase q) :=
      Finset.disjoint_left.mpr fun x hx hr => (mem_sdiff.mp (hRX (mem_erase.mp hr).2)).2
        (mem_filter.mp hx).1
    have hSub : U.filter (Bare G a) ∪ R.erase q ⊆ H.filter (Bare G a) := by
      intro x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_filter.mpr ⟨hUH (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      · exact mem_filter.mpr ⟨hXH (hRX (mem_erase.mp hx).2),(haCross x hx).1⟩
    have hHigh := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) a
    exact (eq_of_subset_of_card_le hSub (by
      rw [card_union_of_disjoint hDis,card_erase_of_mem hq,hR3]
      change bareContacts G H a ≤ bareContacts G U a + (3 - 1)
      have ha2 : bareContacts G U a = 2 := (mem_filter.mp ha).2
      omega)).symm
  · intro r hr
    obtain ⟨hrq,hrR⟩ := mem_erase.mp hr
    obtain ⟨hrX,hr0⟩ := mem_filter.mp hrR
    have hqr : Bare G q r := (hCross _ (hA.choose_spec)).2.2.2 r hr |>.2
    have hEq : H.filter (Bare G r) = insert q A := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH,hrx⟩ := mem_filter.mp hx
        have hxU : x ∉ U := fun he => by
          have hh : 0 < bareContacts G U r := card_pos.mpr ⟨x,mem_filter.mpr ⟨he,hrx⟩⟩
          omega
        have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
        rw [← hCover] at hxX
        rcases mem_union.mp hxX with ha | hR
        · exact mem_insert_of_mem ha
        · by_cases hxq : x = q
          · exact mem_insert.mpr (Or.inl hxq)
          · have hqx : Bare G q x := ((hCross _ hA.choose_spec).2.2.2 x
                (mem_erase.mpr ⟨hxq,hR⟩)).2
            exact False.elim (hrx.2 ⟨q,hqr.1,hqx.1⟩)
      · intro hx
        rcases mem_insert.mp hx with he | ha
        · subst x
          exact mem_filter.mpr ⟨hXH (hRX hq),hRev hqr⟩
        · exact mem_filter.mpr ⟨hXH (hAX ha),hRev ((hCross x ha).2.2.2 r hr).1⟩
    have hFour : bareContacts G H r = 4 := by
      change (H.filter (Bare G r)).card = 4
      rw [hEq,card_insert_of_notMem (fun hh => (Finset.disjoint_left.mp hAR) hh hq),hA3]
    have hrH := hXH hrX
    obtain ⟨hCut,hCut2⟩ := ManyHigh.bare_row_cut (G := G) (H := H) r
    rw [hCut2,hFour] at hCut
    have h11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 r hrH
    have hn11 := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow
      hSpokes hAlpha hP hCount.ge (by omega) hrH
    have hb : bareDegree G r ≤ 9 := by
      by_contra! hn
      exact noP_seven_mixed_inactive_ten_six_impossible hG hNo14 hH hLow hSpokes hAlpha hP
        hCount (hUH hu) (mem_filter.mp hu).2 hpH hp8 hup.1 hrH
        (by omega) (by omega) hr0
    exact ⟨hEq,hb,by omega⟩

#print axioms noP_seven_mixed_isolate_three_double_rows

end Erdos151.Order67.ThirteenHighThirteen
