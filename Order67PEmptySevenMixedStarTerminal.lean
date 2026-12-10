import Order67PEmptySevenMixedProfiles
import Order67PEmptyMixedSpillHighCap

/-! Selected center leaf counts in seven-hub mixed terminals. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

set_option maxHeartbeats 800000 in
open Classical in
theorem noP_seven_mixed_star_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let Z := U.filter fun y => bareContacts G H y = 0
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 9 ≤
        2 * (J ∩ U).card ∧
      88 ≤ (∑ x ∈ J, bareDegree G x) ∧ (∑ x ∈ J, bareDegree G x) ≤ 89 ∧
      ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) ∧
      (J ∩ X).card + (J ∩ U).card = 7 ∧
      (∑ x ∈ J ∩ X, bareContacts G U x) + (Z \ J).card + (J ∩ U).card ≤ 7 ∧
      (Z.Nonempty → (∑ x ∈ J, bareDegree G x) = 88 ∧
        ∀ a ∉ H, bareContacts G J a ≤ 2) ∧
      ((J ∩ U).card = 5 → ∀ a ∉ H, bareContacts G J a ≤ 2) ∧
      (∀ a ∉ H, 2 < bareContacts G J a →
        (J ∩ U).card = 6 ∧ (∑ x ∈ J, bareDegree G x) = 89 ∧
          bareDegree G v = 10 ∧ 0 < bareRemainingExcess G H J u ∧
          (∀ r ∈ X, bareContacts G U r = 0 → spokes G H v = 6 ∧ Bare G v r) ∧
          ∀ r ∈ X, bareContacts G U r = 2 → ¬ Bare G v r) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Z := U.filter fun y => bareContacts G H y = 0
  have hU7 : U.card = 7 := hCount
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hBudget,h88,h89,hk,_,hDefRaw,hExceptional⟩ :=
    noP_seven_bare_mixed_leaf_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  have hCols := card_sdiff_add_card_inter (J ∩ H) U
  have hX : (J ∩ H) \ U = J ∩ X := by
    ext a
    simp [X,and_assoc]
  have hU : J ∩ H ∩ U = J ∩ U := by
    ext a
    simp only [U,mem_filter,mem_inter]
    tauto
  rw [hX,hU,ht] at hCols
  have hExceptionalCap (hz : Z.Nonempty) :
      (∑ x ∈ J, bareDegree G x) = 88 ∧ ∀ a ∉ H, bareContacts G J a ≤ 2 := by
    have hRaw := hExceptional hz
    exact ⟨hRaw,fun a ha =>
      bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal hn huJ
        (mem_inter.mpr ⟨hvJ,hv⟩) huv hr.ge hRaw.le a (fun he => ha (he ▸ hu))⟩
  have hCapFive (hk5 : (J ∩ U).card = 5) (a : Fin 67) (ha : a ∉ H) :
      bareContacts G J a ≤ 2 := by
    by_cases hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88
    · exact bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal hn huJ
        (mem_inter.mpr ⟨hvJ,hv⟩) huv hr.ge hRaw a (fun he => ha (he ▸ hu))
    · have hRawDef := hDefRaw hk5
      have hSlack := hBudget
      change _ + bareRemainingExcess G H J u + _ + 9 ≤ 2 * (J ∩ U).card at hSlack
      rw [hk5] at hSlack
      have hRem : bareRemainingExcess G H J u = 0 := by omega
      let e (b : Fin 67) := bareContacts G J b - 2
      have hLow := low_excess_le_remaining_at_high (u := u) hJ hu
      change (∑ b ∈ (univ \ H : Finset (Fin 67)), e b) ≤ _ at hLow
      have hPoint := single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
        (show a ∈ (univ \ H : Finset (Fin 67)) from mem_sdiff.mpr ⟨mem_univ _,ha⟩)
      change bareContacts G J a - 2 ≤ _ at hPoint
      omega
  have hSpill (a : Fin 67) (ha : a ∉ H) (hgt : 2 < bareContacts G J a) :
      (J ∩ U).card = 6 ∧ (∑ x ∈ J, bareDegree G x) = 89 ∧
        bareDegree G v = 10 ∧ 0 < bareRemainingExcess G H J u ∧
        (∀ r ∈ X, bareContacts G U r = 0 → spokes G H v = 6 ∧ Bare G v r) ∧
        ∀ r ∈ X, bareContacts G U r = 2 → ¬ Bare G v r := by
    have hk6 := hk.resolve_left (fun h => (not_le_of_gt hgt) (hCapFive h a ha))
    change (J ∩ U).card = 6 at hk6
    have hRaw : (∑ x ∈ J, bareDegree G x) = 89 := by
      by_contra hn89
      exact (not_le_of_gt hgt) (bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLocal hn
        huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hr.ge (by omega) a (fun he => ha (he ▸ hu)))
    have hOne : (J ∩ X).card = 1 := by omega
    have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
    have hJS : J ∩ X = {v} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hvJ,hvX⟩))
      (by rw [hOne,card_singleton])).symm
    have hEq : (J ∩ H) \ (J ∩ U) = J ∩ X := by
      ext z
      simp only [X,mem_sdiff,mem_inter]
      tauto
    have hSum := noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade (g := bareDegree G v)
      hLow (fun x hx => by
        change x ∈ (J ∩ H) \ (J ∩ U) at hx
        rw [hEq,hJS] at hx
        obtain rfl := mem_singleton.mp hx
        exact le_rfl)
      (fun _ hx hx8 => noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hx hx8)
      hn ht hk6
    have hv11 := (noP_grade_caps_of_eight_spoke_count_ge_seven
      hG hNo14 hH hLow hSpokes hAlpha hP hCount.ge).1 v hv
    have hvNot11 := noP_seven_or_eight_bare_grade_ne_eleven hG hNo14 hH hLow
      hSpokes hAlpha hP hCount.ge (by omega) hv
    let e (x : Fin 67) := bareContacts G J x - 2
    have hh := low_excess_le_remaining_at_high (u := u) hJ hu
    change (∑ x ∈ (univ \ H : Finset (Fin 67)), e x) ≤ _ at hh
    have hPoint := single_le_sum (f := e) (fun _ _ => Nat.zero_le _)
      (show a ∈ (univ \ H : Finset (Fin 67)) from mem_sdiff.mpr ⟨mem_univ _,ha⟩)
    change bareContacts G J a - 2 ≤ _ at hPoint
    have hv10 : bareDegree G v = 10 := by omega
    have hRem : 0 < bareRemainingExcess G H J u := by omega
    refine ⟨hk6,hRaw,hv10,hRem,?_,?_⟩
    swap
    · intro r hrX hr2 hvr
      have hrH := (mem_sdiff.mp hrX).1
      have hrJ : r ∉ J := fun h => hJ hvJ h hvr.1.ne hvr.1
      have hru : r ≠ u := fun he => (mem_sdiff.mp hrX).2 (he ▸ mem_filter.mpr ⟨hu,hu8⟩)
      have hCapR := mixed_local_twelve_positive_remaining_excess_bounds_high_crossings
        hG hNo14 hJ hLocal hn huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hr.ge hRaw.le hRem
        r (mem_erase.mpr ⟨hru,mem_sdiff.mpr ⟨hrH,hrJ⟩⟩)
      have hO : U \ J = {u} := by
        have hh := card_sdiff_add_card_inter U J
        rw [inter_comm U J,hk6,hU7] at hh
        exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_sdiff.mpr
          ⟨mem_filter.mpr ⟨hu,hu8⟩,huJ⟩)) (by
            rw [card_singleton]
            change (U \ J).card ≤ 1
            omega)).symm
      have hLeaf (x : Fin 67) (hx : x ∈ U.filter (Bare G r)) :
          x ∈ (J ∩ H).filter (Bare G r) := by
        obtain ⟨hxU,hrx⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,(mem_filter.mp hxU).1⟩,hrx⟩
        by_contra hxJ
        have he : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
        rw [hO] at he
        have heu := mem_singleton.mp he
        subst x
        exact hvr.1.ne ((noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow
          hSpokes hAlpha hP hu hu8 hv huv r hrH hrx.1.symm).symm)
      have hSub : insert v (U.filter (Bare G r)) ⊆ (J ∩ H).filter (Bare G r) :=
        insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,
          ⟨hvr.1.symm,fun ⟨z,hzr,hzv⟩ => hvr.2 ⟨z,hzv,hzr⟩⟩⟩) hLeaf
      have hCount := card_le_card hSub
      have hvOut : v ∉ U.filter (Bare G r) := fun h =>
        hv8 (mem_filter.mp (mem_filter.mp h).1).2
      rw [card_insert_of_notMem hvOut] at hCount
      change bareContacts G U r + 1 ≤ bareContacts G (J ∩ H) r at hCount
      change bareContacts G U r = 2 at hr2
      omega
    intro r hr hr0
    have hrH := (mem_sdiff.mp hr).1
    have hrU := (mem_sdiff.mp hr).2
    have hrNe : r ≠ v := by
      intro he
      subst r
      have hRev : Bare G v u := ⟨huv.1.symm,fun ⟨z,hzv,hzu⟩ => huv.2 ⟨z,hzu,hzv⟩⟩
      have hh : 0 < bareContacts G U v := card_pos.mpr
        ⟨u,mem_filter.mpr ⟨mem_filter.mpr ⟨hu,hu8⟩,hRev⟩⟩
      omega
    have hrJ : r ∉ J := by
      intro h
      have hh : r ∈ J ∩ X := mem_inter.mpr ⟨h,hr⟩
      rw [hJS] at hh
      exact hrNe (mem_singleton.mp hh)
    have hrO : r ∈ (H \ J).erase u := mem_erase.mpr
      ⟨fun he => hrU (he ▸ mem_filter.mpr ⟨hu,hu8⟩),mem_sdiff.mpr ⟨hrH,hrJ⟩⟩
    have hrFilter : (J ∩ H).filter (Bare G r) ⊆ {v} := by
      intro x hx
      obtain ⟨hxS,hrx⟩ := mem_filter.mp hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
      have hxU : x ∉ U := fun h => by
        have hh : 0 < bareContacts G U r := card_pos.mpr ⟨x,mem_filter.mpr ⟨h,hrx⟩⟩
        omega
      have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,mem_sdiff.mpr ⟨hxH,hxU⟩⟩
      rw [hJS] at hh
      exact hh
    have hrCap := card_le_card hrFilter
    rw [card_singleton] at hrCap
    change bareContacts G (J ∩ H) r ≤ 1 at hrCap
    let d (x : Fin 67) := 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0)
    let δ := ∑ x ∈ J ∩ H, (7 - spokes G H x)
    have hShort := single_le_sum (s := (H \ J).erase u) (f := d) (fun _ _ => Nat.zero_le _) hrO
    change d r ≤ ∑ x ∈ (H \ J).erase u, d x at hShort
    have hAtR : d r = 2 - bareContacts G (J ∩ H) r := by simp [d,hrU]
    rw [hAtR] at hShort
    have hd := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩)
    change 7 - spokes G H v ≤ δ at hd
    have hMarked := hBudget
    change δ + bareRemainingExcess G H J u + (∑ x ∈ (H \ J).erase u, d x) + 9 ≤
      2 * (J ∩ U).card at hMarked
    rw [hk6] at hMarked
    have hvNot7 : spokes G H v ≠ 7 := fun h =>
      noP_seven_mixed_grade_ten_seven_impossible hG hNo14 hH hLow hSpokes hAlpha hP
        hCount hu hu8 hv hv8 huv.1 hv h hv10
    have hv6 : spokes G H v = 6 := by have := hSpokes v hv; omega
    have hrPos : 0 < bareContacts G (J ∩ H) r := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hrPos
    have he := mem_singleton.mp (hrFilter hx)
    subst x
    have hrp := (mem_filter.mp hx).2
    exact ⟨hv6,⟨hrp.1.symm,fun ⟨z,hzv,hzr⟩ => hrp.2 ⟨z,hzr,hzv⟩⟩⟩
  refine ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hBudget,h88,h89,hk,hCols,?_,
    hExceptionalCap,hCapFive,hSpill⟩
  have hSum := sum_bareContacts_comm (G := G) (J ∩ X) U
  change _ + (Z \ J).card + (J ∩ U).card ≤ 7
  rw [hSum]
  have hCross (a : Fin 67) (ha : a ∈ U) :
      bareContacts G (J ∩ X) a ≤ if a ∈ (U \ J) \ Z then 1 else 0 := by
    have haH := (mem_filter.mp ha).1
    have hMon : bareContacts G (J ∩ X) a ≤ bareContacts G H a :=
      card_le_card (filter_subset_filter _ (inter_subset_right.trans sdiff_subset))
    by_cases haJ : a ∈ J
    · have hZero : bareContacts G (J ∩ X) a = 0 := by
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro b hb
        obtain ⟨hbS,hab⟩ := mem_filter.mp hb
        exact hJ haJ (mem_inter.mp hbS).1 hab.1.ne hab.1
      omega
    · by_cases haZ : a ∈ Z
      · have hZero := (mem_filter.mp haZ).2
        omega
      · have hOne := noP_eight_spoke_high_contacts_le_one hG hNo14 hH hLow hSpokes
          hAlpha hP haH (mem_filter.mp ha).2
        rw [if_pos (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨ha,haJ⟩,haZ⟩)]
        omega
  have hh := sum_le_sum hCross
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hh
  have he : U.filter (fun a => a ∈ (U \ J) \ Z) = (U \ J) \ Z := by
    ext a
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [he] at hh
  have hEq : (U \ J) ∩ Z = Z \ J := by
    ext a
    simp only [Z,mem_inter,mem_sdiff,mem_filter]
    tauto
  have hPart := card_sdiff_add_card_inter (U \ J) Z
  rw [hEq] at hPart
  have hUPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hU7] at hUPart
  omega

#print axioms noP_seven_mixed_star_terminal

open Classical in
theorem noP_seven_mixed_double_has_inactive_center
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {v : Fin 67} (hv : v ∈ H) (hv8 : spokes G H v ≠ 8)
    (hv2 : bareContacts G (H.filter (fun y => spokes G H y = 8)) v = 2) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ z ∈ H \ U, z ≠ v ∧ bareContacts G U z = 0 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hvPos : 0 < bareContacts G U v := by change bareContacts G U v = 2 at hv2; omega
  obtain ⟨u,hu⟩ := card_pos.mp hvPos
  obtain ⟨huU,hvu⟩ := mem_filter.mp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp huU
  have huv : Bare G u v := ⟨hvu.1.symm,fun ⟨a,hau,hav⟩ => hvu.2 ⟨a,hav,hau⟩⟩
  obtain ⟨J,_,_,hvJ,_,_,_,_,_,_,_,hk,hWidth,hCountLeaves,_,_,_⟩ :=
    noP_seven_mixed_star_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      huH hu8 hv hv8 huv
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  change (J ∩ X).card + (J ∩ U).card = 7 at hWidth
  change (∑ x ∈ J ∩ X, bareContacts G U x) + _ + (J ∩ U).card ≤ 7 at hCountLeaves
  have hvSel : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,hvX⟩
  have hOne := single_le_sum (s := J ∩ X) (f := fun x => bareContacts G U x)
    (fun _ _ => Nat.zero_le _) hvSel
  change bareContacts G U v = 2 at hv2
  have hSel2 : (J ∩ X).card = 2 := by omega
  obtain ⟨z,hz⟩ := card_pos.mp (by rw [card_erase_of_mem hvSel,hSel2]; decide :
    0 < ((J ∩ X).erase v).card)
  obtain ⟨hzv,hzS⟩ := mem_erase.mp hz
  have hRest := sum_erase_add (J ∩ X) (fun x => bareContacts G U x) hvSel
  have hzCost := single_le_sum (s := (J ∩ X).erase v) (f := fun x => bareContacts G U x)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzv,hzS⟩)
  refine ⟨z,(mem_inter.mp hzS).2,hzv,?_⟩
  change bareContacts G U z = 0
  omega

#print axioms noP_seven_mixed_double_has_inactive_center

open Classical in
theorem noP_seven_mixed_no_211111
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (X.filter fun x => bareContacts G U x = 2).Nonempty →
      (X.filter fun x => bareContacts G U x = 0).Nonempty := by
  intro U X hTwo
  obtain ⟨v,hv⟩ := hTwo
  obtain ⟨hvX,hv2⟩ := mem_filter.mp hv
  obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hvX
  have hv8 : spokes G H v ≠ 8 := fun he => hvU (mem_filter.mpr ⟨hvH,he⟩)
  obtain ⟨z,hz,_,hz0⟩ := noP_seven_mixed_double_has_inactive_center
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hvH hv8 hv2
  exact ⟨z,mem_filter.mpr ⟨hz,hz0⟩⟩

#print axioms noP_seven_mixed_no_211111

open Classical in
theorem noP_seven_mixed_double_terminal_omits_just_its_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    (hv2 : bareContacts G (H.filter (fun y => spokes G H y = 8)) v = 2) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ v ∈ J ∧ u ∉ J ∧
      bareContacts G (J \ H) u = 5 ∧ U \ J = U.filter (Bare G v) ∧
      ∀ a ∉ H, bareContacts G J a ≤ 2 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  obtain ⟨J,hJ,_,hvJ,huJ,_,_,hr,_,_,_,hk,_,hCost,_,hCap,_⟩ :=
    noP_seven_mixed_star_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv hv8 huv
  have hV : v ∈ J ∩ X := mem_inter.mpr ⟨hvJ,mem_sdiff.mpr
    ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩⟩
  have hPoint := single_le_sum (s := J ∩ X) (f := fun x => bareContacts G U x)
    (fun _ _ => Nat.zero_le _) hV
  change bareContacts G U v = 2 at hv2
  change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
  change (∑ x ∈ J ∩ X, bareContacts G U x) + _ + (J ∩ U).card ≤ 7 at hCost
  have hk5 : (J ∩ U).card = 5 := by omega
  have hSub : U.filter (Bare G v) ⊆ U \ J := by
    intro a ha
    obtain ⟨haU,hva⟩ := mem_filter.mp ha
    exact mem_sdiff.mpr ⟨haU,fun haJ => hJ hvJ haJ hva.1.ne hva.1⟩
  have hCard := card_sdiff_add_card_inter U J
  rw [inter_comm U J,hk5,show U.card = 7 from hCount] at hCard
  have hEq : U \ J = U.filter (Bare G v) :=
    (eq_of_subset_of_card_le hSub (by change (U \ J).card ≤ bareContacts G U v; omega)).symm
  exact ⟨J,hJ,hvJ,huJ,hr,hEq,hCap hk5⟩

#print axioms noP_seven_mixed_double_terminal_omits_just_its_leaves

end Erdos151.Order67.ThirteenHighThirteen
