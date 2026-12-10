import Order67PEmptySevenMixedIsolateGrades

/-! Exact mixed-leaf terminal alternatives with the unique seven-hub isolate. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_isolate_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J, bareDegree G x) = 88 ∧
      (∀ a ≠ u, bareContacts G J a ≤ 2) ∧
      (((J ∩ U).card = 6 ∧ z ∈ J ∧ bareDegree G p = 10 ∧ spokes G H p ≤ 6) ∨
        ((J ∩ U).card = 5 ∧ z ∉ J ∧
          ∀ a ∈ J ∩ X, bareDegree G a = 9 ∧ spokes G H a = 7) ∨
        ((J ∩ U).card = 5 ∧ z ∈ J ∧
          ∃ a b, a ≠ b ∧ J ∩ X = {a,b} ∧ bareDegree G a = 10 ∧
            spokes G H a = 6 ∧ bareDegree G b = 9 ∧ spokes G H b = 7 ∧
              (∀ y ∈ X \ J, bareContacts G (J ∩ H) y = 2) ∧
              (∀ y ∈ (U \ J).erase u, 1 ≤ bareContacts G (J ∩ H) y))) := by
  intro U X z hz hz0 u hu p hp hup
  let Z := U.filter fun x => bareContacts G H x = 0
  have hZ : Z.card = 1 := by
    have he : Z = H.filter (fun x => spokes G H x = 8 ∧ bareContacts G H x = 0) := by
      ext x
      simp [U,Z,and_assoc]
    rw [he]
    exact noP_seven_mixed_has_unique_isolate hG hNo14 hH hLow hSpokes hAlpha hP hCount
  have hzZ : z ∈ Z := mem_filter.mpr ⟨hz,hz0⟩
  have hZEq : Z = {z} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hzZ)
    (by rw [card_singleton,hZ])).symm
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun he => hpU (mem_filter.mpr ⟨hpH,he⟩)
  obtain ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hR,hBudget,h88,_,hk,_,_,hRaw,hδ,hSel⟩ :=
    noP_seven_bare_mixed_leaf_terminal_with_isolate_deficit hG hNo14 hH hLow hSpokes
      hAlpha hP hCount huH hu8 hpH hp8 hup
  have hZpos : Z.Nonempty := ⟨z,hzZ⟩
  have hB := hRaw hZpos
  have hCap := bare_mixed_local_twelve_no_excess_off_root
    hG hNo14 hJ hLocal hn huJ (mem_inter.mpr ⟨hpJ,hpH⟩) hup hR.ge hB.le
  refine ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hR,hB,hCap,?_⟩
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  rcases hk with h5 | h6
  · have hDef := hδ h5 hZpos
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) = (J ∩ Z).card at hDef
    by_cases hzJ : z ∈ J
    · right; right
      have hOne : J ∩ Z = {z} := by
        rw [hZEq,inter_eq_right.mpr (singleton_subset_iff.mpr hzJ)]
      rw [hOne,card_singleton] at hDef
      obtain ⟨a,b,hab,hAB,ha10,ha6,hb9,hb7⟩ :=
        noP_seven_mixed_five_selected_isolate_grades hG hNo14 hH hLow hSpokes hAlpha hP
          hCount huH hu8 hpH hp8 hup hn ht h88 (mem_inter.mpr ⟨hzJ,hz⟩) hz0 h5 hDef.le
      let W := (H \ J).erase u
      let d (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
      change _ + _ + (∑ x ∈ W, d x) + 9 ≤ 2 * (J ∩ U).card at hBudget
      rw [hDef,h5] at hBudget
      have hZero (y : Fin 67) (hy : y ∈ W) : d y = 0 := by
        have hShort := single_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) hy
        omega
      refine ⟨h5,hzJ,a,b,hab,hAB,ha10,ha6,hb9,hb7,?_,?_⟩
      · intro y hy
        obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
        obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
        have hyu : y ≠ u := fun he => hyU (he ▸ hu)
        have hyW : y ∈ W := mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩
        have hShort := hZero y hyW
        simp only [d,if_neg hyU,Nat.sub_zero] at hShort
        have hMono : bareContacts G (J ∩ H) y ≤ bareContacts G J y :=
          card_le_card (filter_subset_filter _ inter_subset_left)
        have := hCap y hyu
        omega
      · intro y hy
        obtain ⟨hyu,hy⟩ := mem_erase.mp hy
        obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp hy
        have hyW : y ∈ W := mem_erase.mpr
          ⟨hyu,mem_sdiff.mpr ⟨(mem_filter.mp hyU).1,hyJ⟩⟩
        have hShort := hZero y hyW
        simp only [d,if_pos hyU] at hShort
        omega
    · right; left
      have hEmpty : J ∩ Z = ∅ := by
        rw [hZEq]
        ext a
        simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
        rintro ⟨ha,he⟩
        exact hzJ (he ▸ ha)
      rw [hEmpty,card_empty] at hDef
      refine ⟨h5,hzJ,?_⟩
      intro a ha
      obtain ⟨haJ,haX⟩ := mem_inter.mp ha
      obtain ⟨haH,haU⟩ := mem_sdiff.mp haX
      have hh := noP_seven_mixed_five_omitted_isolate_grades hG hNo14 hH hLow hSpokes hAlpha
        hP hCount huH hu8 hpH hp8 hup hn ht h88 hDef a (mem_inter.mpr ⟨haJ,haH⟩)
      exact ⟨hh.1,hh.2 (fun he => haU (mem_filter.mpr ⟨haH,he⟩))⟩
  · left
    have hzJ := hSel h6 hzZ
    exact ⟨h6,hzJ,noP_seven_mixed_six_selected_isolate_parent_grade hG hNo14 hH hLow
      hSpokes hAlpha hP hCount huH hu8 (mem_inter.mpr ⟨hpJ,hpH⟩) hp8 hup hn ht
      h88 (mem_inter.mpr ⟨hzJ,hz⟩) hz0 h6⟩

#print axioms noP_seven_mixed_isolate_terminal_profile

open Classical in
theorem noP_seven_mixed_isolate_double_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p → bareContacts G U p = 2 →
    ∃ (J : Finset (Fin 67)) (q : Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ u ∉ J ∧
      z ∈ J ∧ q ∈ X ∧ p ≠ q ∧ J ∩ X = {p,q} ∧ U \ J = U.filter (Bare G p) ∧
      bareDegree G p = 10 ∧ spokes G H p = 6 ∧ bareContacts G U q = 0 ∧
      bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      ∀ y ∈ X \ J, bareContacts G (J ∩ H) y = 2 := by
  intro U X z hz hz0 u hu p hp hup hp2
  have hUH : U ⊆ H := filter_subset _ _
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  obtain ⟨J,hJ,_,hpJ,huJ,_,_,_,_,_,hCase⟩ := noP_seven_mixed_isolate_terminal_profile
    hG hNo14 hH hLow hSpokes hAlpha hP hCount z hz hz0 u hu p hp hup
  have hLeaves : U.filter (Bare G p) ⊆ U \ J := fun x hx =>
    mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h =>
      hJ hpJ h (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1⟩
  have hOmin := card_le_card hLeaves
  change bareContacts G U p ≤ (U \ J).card at hOmin
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,show U.card = 7 from hCount] at hPart
  have hk : (J ∩ U).card ≤ 5 := by omega
  have hzNo : z ∉ U.filter (Bare G p) := fun h => by
    have hh : 0 < bareContacts G H z := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨(mem_sdiff.mp hp).1,hRev (mem_filter.mp h).2⟩⟩
    omega
  have hEqual (h5 : (J ∩ U).card = 5) : U \ J = U.filter (Bare G p) :=
    (eq_of_subset_of_card_le hLeaves (by change (U \ J).card ≤ bareContacts G U p; omega)).symm
  rcases hCase with ⟨h6,_⟩ | ⟨h5,hzJ,_⟩ | ⟨h5,hzJ,a,b,hab,hAB,ha10,ha6,hb9,hb7,hSat,_⟩
  · change (J ∩ U).card = 6 at h6
    omega
  · exact False.elim (hzNo ((hEqual h5) ▸ mem_sdiff.mpr ⟨hz,hzJ⟩))
  have hO := hEqual h5
  have hpAB : p ∈ ({a,b} : Finset (Fin 67)) := hAB ▸ mem_inter.mpr ⟨hpJ,hp⟩
  have hInactive (q : Fin 67) (hq : q ∈ J ∩ X) (hqp : q ≠ p) : bareContacts G U q = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxU,hqx⟩ := mem_filter.mp hx
    have hxOut : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,fun hh =>
      hJ (mem_inter.mp hq).1 hh hqx.1.ne hqx.1⟩
    rw [hO] at hxOut
    exact hqp (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
      hSpokes hAlpha hP (hUH hxU) (mem_filter.mp hxU).2 (mem_sdiff.mp hp).1
      (hRev (mem_filter.mp hxOut).2) q (mem_sdiff.mp (mem_inter.mp hq).2).1 hqx.1.symm)
  have ha : a ∈ J ∩ X := by rw [hAB]; simp
  have hb : b ∈ J ∩ X := by rw [hAB]; simp
  rcases mem_insert.mp hpAB with he | he
  · subst p
    exact ⟨J,b,hJ,hpJ,huJ,hzJ,(mem_inter.mp hb).2,hab,hAB,hO,
      ha10,ha6,hInactive b hb hab.symm,hb9,hb7,hSat⟩
  · have heq : p = b := mem_singleton.mp he
    subst p
    have haX := (mem_inter.mp ha).2
    have haH := (mem_sdiff.mp haX).1
    exact False.elim (noP_seven_mixed_inactive_ten_six_impossible hG hNo14 hH hLow
      hSpokes hAlpha hP hCount (hUH hu) (mem_filter.mp hu).2 (mem_sdiff.mp hp).1
      (fun he => (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1,he⟩))
      hup.1 haH ha6 ha10 (hInactive a ha hab))

#print axioms noP_seven_mixed_isolate_double_terminal

open Classical in
theorem noP_seven_mixed_isolate_double_crossings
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
    bareDegree G p = 10 ∧ spokes G H p = 6 ∧
      ∃ q ∈ X, p ≠ q ∧ ¬ G.Adj p q ∧ bareContacts G U q = 0 ∧
      bareDegree G q = 9 ∧ spokes G H q = 7 ∧
      ∀ y ∈ X \ ({p,q} : Finset (Fin 67)),
        bareContacts G ({p,q} : Finset (Fin 67)) y + bareContacts G U y = 2 := by
  intro U X z hz hz0 p hp hp2
  have hUH : U ⊆ H := filter_subset _ _
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hpPos : 0 < bareContacts G U p := by omega
  obtain ⟨u,hu⟩ := card_pos.mp hpPos
  obtain ⟨huU,hpu⟩ := mem_filter.mp hu
  obtain ⟨J,q,hJ,hpJ,_,_,hq,hpq,hAB,hO,hp10,hp6,hq0,hq9,hq7,hSat⟩ :=
    noP_seven_mixed_isolate_double_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      z hz hz0 u huU p hp (hRev hpu) hp2
  have hqJ : q ∈ J := (mem_inter.mp (hAB ▸
    (by simp : q ∈ ({p,q} : Finset (Fin 67))))).1
  refine ⟨hp10,hp6,q,hq,hpq,hJ hpJ hqJ hpq,hq0,hq9,hq7,?_⟩
  intro y hy
  obtain ⟨hyX,hyPQ⟩ := mem_sdiff.mp hy
  have hyH := (mem_sdiff.mp hyX).1
  have hyJ : y ∉ J := fun hh => hyPQ (hAB ▸ mem_inter.mpr ⟨hh,hyX⟩)
  have hExact := hSat y (mem_sdiff.mpr ⟨hyX,hyJ⟩)
  have hOther : bareContacts G (J ∩ U) y = bareContacts G U y := by
    change ((J ∩ U).filter (Bare G y)).card = (U.filter (Bare G y)).card
    congr 1
    apply Subset.antisymm
    · exact filter_subset_filter _ inter_subset_right
    · intro x hx
      obtain ⟨hxU,hyx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,hxU⟩,hyx⟩
      by_contra hxJ
      have hh : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
      rw [hO] at hh
      have he := noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
        hSpokes hAlpha hP (hUH hxU) (mem_filter.mp hxU).2 (mem_sdiff.mp hp).1
        (hRev (mem_filter.mp hh).2) y hyH hyx.1.symm
      exact hyJ (he ▸ hpJ)
  have hSplit := bareContacts_partition (G := G) (I := J ∩ H) (H := U) y
  have hXEq : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
  have hUEq : J ∩ H ∩ U = J ∩ U := by
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
  rw [hXEq,hUEq,hAB,hOther,hExact] at hSplit
  exact hSplit

#print axioms noP_seven_mixed_isolate_double_crossings

end Erdos151.Order67.ThirteenHighThirteen
