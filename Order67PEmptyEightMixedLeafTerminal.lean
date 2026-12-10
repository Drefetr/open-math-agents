import Order67PEmptyEightMixedGrade
import Order67ThirteenHighThirteenPSevenSupport

/-! Raw degree and shortage accounting at a bare mixed leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem eight_spoke_raw_with_isolate_count
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hUgrade : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x ≤ 9) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    (∑ x ∈ J ∩ U, bareDegree G x) + (J ∩ Z).card ≤ 9 * (J ∩ U).card := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  let K := J ∩ U
  change (∑ x ∈ K, bareDegree G x) + (J ∩ Z).card ≤ 9 * K.card
  have hEach (x : Fin 67) (hx : x ∈ K) :
      bareDegree G x + (if x ∈ Z then 1 else 0) ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    have hb := hUgrade x hxH hx8
    have hc := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    by_cases hz : x ∈ Z
    · have hz0 := (mem_filter.mp hz).2
      simp only [if_pos hz]
      omega
    · simpa [hz] using hb
  have hFilt : K.filter (fun x => x ∈ Z) = J ∩ Z := by
    ext x
    simp only [K,Z,mem_inter,mem_filter]
    tauto
  have hle := sum_le_sum hEach
  rw [sum_add_distrib,← sum_filter,hFilt,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,mul_one] at hle
  rwa [Nat.mul_comm K.card 9] at hle

open Classical in
theorem noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    {g : ℕ}
    (hGrade : ∀ x ∈ (J ∩ H) \ (J ∩ H.filter (fun y => spokes G H y = 8)),
      bareDegree G x ≤ g)
    (hUgrade : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x ≤ 9)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hk : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    (∑ x ∈ J, bareDegree G x) + (J ∩ Z).card ≤ 79 + g := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  let K := J ∩ U
  let S := J ∩ H
  have hK : K.card = 6 := hk
  have hS : S.card = 7 := ht
  have hKS : K ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hSumK := eight_spoke_raw_with_isolate_count (J := J) hUgrade
  change (∑ x ∈ K, bareDegree G x) + (J ∩ Z).card ≤ 9 * K.card at hSumK
  have hRest := sum_le_sum (s := S \ K)
    (fun x hx => hGrade x hx)
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hRest hL
  have hPart := card_sdiff_add_card_eq_card hKS
  have hPartL := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPartL
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  have hSplitL := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + _ = _ at hSplitL
  rw [sdiff_inter_self_left] at hSplitL
  have hRestCard : (S \ K).card = 1 := by omega
  rw [hRestCard,one_mul] at hRest
  change (∑ x ∈ J, bareDegree G x) + (J ∩ Z).card ≤ 79 + g
  omega

open Classical in
theorem noP_eight_mixed_six_raw_add_selected_isolates_le
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hUgrade : ∀ x ∈ H, spokes G H x = 8 → bareDegree G x ≤ 9)
    (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (hk : (J ∩ H.filter (fun y => spokes G H y = 8)).card = 6) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    (∑ x ∈ J, bareDegree G x) + (J ∩ Z).card ≤ 89 :=
  noP_eight_mixed_six_raw_add_selected_isolates_le_of_grade hLow
    (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2) hUgrade hn ht hk

#print axioms noP_eight_mixed_six_raw_add_selected_isolates_le

open Classical in
theorem noP_eight_bare_mixed_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
        2 * (J ∩ U).card ∧
      88 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (((J ∩ U).card = 5 ∧ Z = ∅) ∨
        ((J ∩ U).card = 6 ∧ (J ∩ Z).card ≤ 1 ∧ Z.card ≤ 2 ∧
          (Z.card = 2 → bareDegree G v = 10 ∧ spokes G H v = 6 ∧
            (∀ x ∈ U, Bare G x v → x = u) ∧
            ∀ y ∈ H, spokes G H y ≠ 8 → y ≠ v → 2 ≤ bareContacts G (J ∩ H) y))) := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  obtain ⟨J,hJ,hLocal,hvJ,huJ,h12,ht,hr,hSlack⟩ :=
    noP_eight_missed_high_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hu hu8 hv (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,huv.1.symm,hvx⟩)
  let S := J ∩ H
  let K := J ∩ U
  let W := (H \ J).erase u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let d (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let B := ∑ x ∈ J, bareDegree G x
  have hU : U.card = 8 := hCount
  have hS : S.card = 7 := ht
  change δ + _ + (∑ y ∈ W, d y) + 10 ≤ 2 * K.card at hSlack
  have hKS : K ⊆ S := by
    intro x hx
    obtain ⟨hxJ,hxU⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩
  have hCapK : K.card ≤ 6 := by
    have hvK : v ∉ K := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
    have hSub : insert v K ⊆ S :=
      insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,hKS⟩
    have hle := card_le_card hSub
    rw [card_insert_of_notMem hvK] at hle
    omega
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
  have hRaw := cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hFloor
  change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hRaw
  have h88 : 88 ≤ B := by omega
  obtain ⟨hGrade,hSeven⟩ := noP_eight_mixed_grade_caps hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hu hu8 hv hv8 huv.1
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hPartL := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPartL
  have hPart := card_sdiff_add_card_eq_card hKS
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  have hSplitL := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + _ = B at hSplitL
  rw [sdiff_inter_self_left] at hSplitL
  have hSumK : (∑ x ∈ K, bareDegree G x) + (J ∩ Z).card ≤ 9 * K.card := by
    exact eight_spoke_raw_with_isolate_count
      (fun x hx hx8 => hSeven x hx (by omega))
  have hNoZ : u ∉ Z := by
    intro h
    have hz := (mem_filter.mp h).2
    have hpos : 0 < bareContacts G H u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,huv⟩⟩
    omega
  have hZsub : Z \ J ⊆ (U \ J).erase u := by
    intro y hy
    obtain ⟨hyZ,hyJ⟩ := mem_sdiff.mp hy
    exact mem_erase.mpr ⟨fun e => hNoZ (e ▸ hyZ),mem_sdiff.mpr ⟨(mem_filter.mp hyZ).1,hyJ⟩⟩
  have hZpart := card_sdiff_add_card_inter Z J
  rw [inter_comm Z J] at hZpart
  have hKpart := card_sdiff_add_card_inter U J
  rw [inter_comm U J] at hKpart
  change (U \ J).card + K.card = U.card at hKpart
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hZout := card_le_card hZsub
  rw [card_erase_of_mem (mem_sdiff.mpr ⟨huU,huJ⟩)] at hZout
  have hZshort (y : Fin 67) (hy : y ∈ Z \ J) : y ∈ W ∧ d y = 1 := by
    obtain ⟨hne,hyUJ⟩ := mem_erase.mp (hZsub hy)
    obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp hyUJ
    have hz0 := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hMono : bareContacts G S y ≤ bareContacts G H y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    refine ⟨mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨(mem_filter.mp hyU).1,hyJ⟩⟩,?_⟩
    simp only [d,if_pos hyU]
    omega
  refine ⟨J,hJ,hLocal,hvJ,huJ,h12,ht,hr,hSlack,h88,?_⟩
  change (K.card = 5 ∧ Z = ∅) ∨
    (K.card = 6 ∧ (J ∩ Z).card ≤ 1 ∧ Z.card ≤ 2 ∧ _)
  by_cases hk5 : K.card = 5
  · left
    have hEach (x : Fin 67) (hx : x ∈ S \ K) : bareDegree G x ≤ 9 := by
      have hxS := (mem_sdiff.mp hx).1
      have hd := single_le_sum (f := fun x => 7 - spokes G H x)
        (fun _ _ => Nat.zero_le _) hxS
      change 7 - spokes G H x ≤ δ at hd
      exact hSeven x (mem_inter.mp hxS).2 (by omega)
    have hRest := sum_le_sum hEach
    rw [sum_const,smul_eq_mul] at hRest
    have hZin : (J ∩ Z).card = 0 := by omega
    have hZom : Z \ J = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨hyW,hd⟩ := hZshort y hy
      have hle := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hyW
      omega
    have hz := congrArg card hZom
    simp only [card_empty] at hz
    exact ⟨hk5,card_eq_zero.mp (by omega)⟩
  · right
    have hk6 : K.card = 6 := by omega
    have hRest := sum_le_sum (s := S \ K)
      (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rw [sum_const,smul_eq_mul] at hRest
    refine ⟨hk6,by omega,by omega,?_⟩
    intro hZ2
    have hZ2' : Z.card = 2 := hZ2
    have hV : S \ K = {v} := by
      have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
      have hvK : v ∉ K := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
      exact (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvS,hvK⟩))
        (by rw [card_singleton]; omega)).symm
    rw [hV,sum_singleton] at hSplit
    have hv10 : bareDegree G v = 10 := by have := hGrade v hv; omega
    have hZom : (Z \ J).card = 1 := by omega
    obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < (Z \ J).card)
    obtain ⟨hzW,hzd⟩ := hZshort z hz
    have hZle := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hzW
    have hDef := single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hvJ,hv⟩ : v ∈ S)
    change 7 - spokes G H v ≤ δ at hDef
    have hv6 : spokes G H v = 6 := by
      have hsp := hSpokes v hv
      by_contra hne
      have := hSeven v hv (by omega)
      omega
    have hOmitted : U \ J = {u,z} := by
      have hzZ := (mem_sdiff.mp hz).1
      have hzU := (mem_filter.mp hzZ).1
      have hzJ := (mem_sdiff.mp hz).2
      have huz : u ≠ z := fun e => hNoZ (e.symm ▸ hzZ)
      have hSub : ({u,z} : Finset (Fin 67)) ⊆ U \ J := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_sdiff.mpr ⟨huU,huJ⟩
        · obtain rfl := mem_singleton.mp hx
          exact mem_sdiff.mpr ⟨hzU,hzJ⟩
      exact (eq_of_subset_of_card_le hSub (by rw [card_pair huz]; omega)).symm
    refine ⟨hv10,hv6,?_,?_⟩
    · intro x hx hxv
      have hxJ : x ∉ J := fun h => hJ h hvJ hxv.1.ne hxv.1
      have hxO : x ∈ U \ J := mem_sdiff.mpr ⟨hx,hxJ⟩
      rw [hOmitted] at hxO
      rcases mem_insert.mp hxO with h | h
      · exact h
      · have hxz := mem_singleton.mp h
        have hz0 := (mem_filter.mp (mem_sdiff.mp hz).1).2
        have hpos : 0 < bareContacts G H x := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,hxv⟩⟩
        rw [hxz] at hpos
        omega
    · intro y hy hy8 hyv
      have hyU : y ∉ U := fun h => hy8 (mem_filter.mp h).2
      have hyJ : y ∉ J := by
        intro h
        have hyK : y ∉ K := fun he => hyU (mem_inter.mp he).2
        have hmem : y ∈ S \ K := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hy⟩,hyK⟩
        exact hyv (mem_singleton.mp (hV ▸ hmem))
      have hyW : y ∈ W := mem_erase.mpr ⟨fun e => hyU (e ▸ huU),mem_sdiff.mpr ⟨hy,hyJ⟩⟩
      have hzU := (mem_filter.mp (mem_sdiff.mp hz).1).1
      have hBoth := add_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) hyW hzW
        (fun he => hyU (he.symm ▸ hzU))
      have hd : d y = 2 - bareContacts G S y := by simp [d,hyU]
      rw [hd,hzd] at hBoth
      change 2 ≤ bareContacts G S y
      omega

#print axioms noP_eight_bare_mixed_leaf_terminal

open Classical in
theorem bare_mixed_local_twelve_no_excess_off_root
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (h12 : J.card = 12)
    (huJ : u ∉ J) (hv : v ∈ J ∩ H) (huv : Bare G u v)
    (hRetain : 5 ≤ bareContacts G (J \ H) u)
    (hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88) :
    ∀ y, y ≠ u → bareContacts G J y ≤ 2 := by
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h12
  have hRoot : 6 ≤ bareContacts G J u := by
    have hSub : insert v ((J \ H).filter (Bare G u)) ⊆ J.filter (Bare G u) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨(mem_inter.mp hv).1,huv⟩
      · obtain ⟨hxJH,hux⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_sdiff.mp hxJH).1,hux⟩
    have hle := card_le_card hSub
    rw [card_insert_of_notMem (fun h => (mem_sdiff.mp (mem_filter.mp h).1).2
      (mem_inter.mp hv).2)] at hle
    change bareContacts G (J \ H) u + 1 ≤ bareContacts G J u at hle
    omega
  intro y hy
  by_cases hyJ : y ∈ J
  · have hEmpty : J.filter (Bare G y) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hJ hyJ (mem_filter.mp hz).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1
    change (J.filter (Bare G y)).card ≤ 2
    simp [hEmpty]
  · have hEx := effective_sum_add_two_excess_le_bare_sum hJ huJ hyJ hy.symm
    change effective G J + (bareContacts G J u - 2) +
      (bareContacts G J y - 2) ≤ _ at hEx
    omega

#print axioms bare_mixed_local_twelve_no_excess_off_root

end Erdos151.Order67.ThirteenHighThirteen
