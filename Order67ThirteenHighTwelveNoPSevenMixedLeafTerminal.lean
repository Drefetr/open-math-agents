import Order67ThirteenHighTwelveNoPSevenMixedCycleFinish
import Order67ThirteenHighTwelveNoPSevenIsolatedImpossible
import Order67PEmptyEightMixedLeafTerminal

/-! Degree and shortage accounting at a seven-hub mixed leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_seven_bare_mixed_leaf_terminal_with_isolate_deficit
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 9 ≤
        2 * (J ∩ U).card ∧
      88 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (∑ x ∈ J, bareDegree G x) ≤ 89 ∧
      ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) ∧ Z.card ≤ 1 ∧
      ((J ∩ U).card = 5 → (∑ x ∈ J, bareDegree G x) ≤
        88 + ∑ x ∈ J ∩ H, (7 - spokes G H x)) ∧
      (Z.Nonempty → (∑ x ∈ J, bareDegree G x) = 88) ∧
      ((J ∩ U).card = 5 → Z.Nonempty →
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) = (J ∩ Z).card) ∧
      ((J ∩ U).card = 6 → Z ⊆ J) := by
  let U := H.filter fun y => spokes G H y = 8
  let Z := U.filter (fun y => bareContacts G H y = 0)
  obtain ⟨probe⟩ := SevenMixedProbe.exists_probe ctx hH hAlpha hP hCount hu hu8 hv hv8 huv.1
  let J := probe.anchors
  have hJ : G.IsIndepSet J := probe.indep
  have h12 : J.card = 12 := probe.card
  have hLocal := ordinary_local_of_maximum_independent probe.indep (probe.card.trans hAlpha.symm)
  have hvJ : v ∈ J := probe.center_selected
  have huJ : u ∉ J := probe.root_omitted
  have ht : (J ∩ H).card = 7 := probe.width
  have hr : bareContacts G (J \ H) u = 5 := probe.retained
  have hSlack := probe.budget
  let S := J ∩ H
  let K := J ∩ U
  let W := (H \ J).erase u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let d (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let B := ∑ x ∈ J, bareDegree G x
  have hU : U.card = 7 := hCount
  have hS : S.card = 7 := ht
  change 9 + δ + bareRemainingExcess G H J u + (∑ y ∈ W, d y) ≤ 2 * K.card at hSlack
  have hSlack9 : δ + bareRemainingExcess G H J u + (∑ y ∈ W, d y) + 9 ≤ 2 * K.card := by omega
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
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ hLocal h12
  have hRaw := cone_terminal_raw_ge_floor_add_retained hJ huJ (mem_inter.mpr ⟨hvJ,hv⟩) huv hFloor
  change 84 + (bareContacts G (J \ H) u - 1) ≤ B at hRaw
  have h88 : 88 ≤ B := by omega
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 :=
    rank_twelve_no_p_seven_mark_grade_le_ten ctx hH hAlpha hP hCount hx
  have hUGrade (x : Fin 67) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
      bareDegree G x ≤ 9 :=
    by have h := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx; omega
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLowSum
  have hPartL := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPartL
  have hPart := card_sdiff_add_card_eq_card hKS
  have hSplit := sum_sdiff (f := bareDegree G) hKS
  have hSplitL := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplitL
  rw [sdiff_inter_self_left] at hSplitL
  have hSumK : (∑ x ∈ K, bareDegree G x) + (J ∩ Z).card ≤ 9 * K.card := by
    have hEach (x : Fin 67) (hx : x ∈ K) :
        bareDegree G x + (if x ∈ Z then 1 else 0) ≤ 9 := by
      obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
      have hb := hUGrade x hxH hx8
      by_cases hz : x ∈ Z
      · have hz0 := (mem_filter.mp hz).2
        have hc := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
        simp only [if_pos hz]
        omega
      · simpa [hz] using hb
    have hFilt : K.filter (fun x => x ∈ Z) = J ∩ Z := by
      ext x
      simp only [K,Z,mem_inter,mem_filter]
      tauto
    have hh := sum_le_sum hEach
    rw [sum_add_distrib,← sum_filter,hFilt,sum_const,sum_const,
      smul_eq_mul,smul_eq_mul,mul_one] at hh
    simpa [Nat.mul_comm] using hh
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
  change (Z \ J).card ≤ (U \ J).card - 1 at hZout
  have hZshort (y : Fin 67) (hy : y ∈ Z \ J) : y ∈ W ∧ d y = 1 := by
    obtain ⟨hne,hyUJ⟩ := mem_erase.mp (hZsub hy)
    obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp hyUJ
    have hz0 := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hMono : bareContacts G S y ≤ bareContacts G H y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    refine ⟨mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨(mem_filter.mp hyU).1,hyJ⟩⟩,?_⟩
    simp only [d,if_pos hyU]
    omega
  have hCosts : (Z \ J).card ≤ ∑ y ∈ W, d y := by
    calc
      (Z \ J).card = ∑ y ∈ Z \ J, d y := by
        rw [sum_congr rfl (fun y hy => (hZshort y hy).2)]
        simp
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun y hy => (hZshort y hy).1)
        (fun _ _ _ => Nat.zero_le _)
  have hKcases : K.card = 5 ∨ K.card = 6 := by omega
  have hRawCap : B + (J ∩ Z).card ≤ (if K.card = 5 then 88 + δ else 89) := by
    rcases hKcases with h5 | h6
    · have hEach (x : Fin 67) (hx : x ∈ S \ K) :
          bareDegree G x ≤ 9 + (7 - spokes G H x) := by
        obtain ⟨hxS,hxK⟩ := mem_sdiff.mp hx
        obtain ⟨hxJ,hxH⟩ := mem_inter.mp hxS
        have hxNot8 : spokes G H x ≠ 8 := fun he =>
          hxK (mem_inter.mpr ⟨hxJ,mem_filter.mpr ⟨hxH,he⟩⟩)
        have hs := ctx.spokesCap x hxH
        have hg := hGrade x hxH
        by_cases hx7 : spokes G H x = 7
        · have hn : bareDegree G x ≠ 10 := fun he =>
            rank_twelve_no_p_seven_grade_ten_seven_impossible ctx hH hAlpha hP hCount hxH hx7 he
          omega
        · omega
      have hRest := sum_le_sum hEach
      rw [sum_add_distrib,sum_const,smul_eq_mul] at hRest
      have hd := sum_le_sum_of_subset_of_nonneg (sdiff_subset : S \ K ⊆ S)
        (f := fun x => 7 - spokes G H x) (fun _ _ _ => Nat.zero_le _)
      change _ ≤ δ at hd
      rw [if_pos h5]
      omega
    · have h := noP_eight_mixed_six_raw_add_selected_isolates_le (J := J)
        ctx.lowGrade hGrade hUGrade h12 ht h6
      rw [if_neg (by omega : K.card ≠ 5)]
      exact h
  have h89 : B ≤ 89 := by
    rcases hKcases with h5 | h6
    · rw [if_pos h5] at hRawCap
      omega
    · rw [if_neg (by omega : K.card ≠ 5)] at hRawCap
      omega
  have hOne : Z.card ≤ 1 := by
    rcases hKcases with h5 | h6
    · rw [if_pos h5] at hRawCap
      omega
    · rw [if_neg (by omega : K.card ≠ 5)] at hRawCap
      omega
  refine ⟨J,hJ,hLocal,hvJ,huJ,h12,ht,hr,hSlack9,h88,h89,hKcases,hOne,?_,?_,?_,?_⟩
  · intro hk5
    change K.card = 5 at hk5
    rw [if_pos hk5] at hRawCap
    change B ≤ 88 + δ
    omega
  · intro hZpos
    change Z.Nonempty at hZpos
    have hZcard := card_pos.mpr hZpos
    change B = 88
    rcases hKcases with h5 | h6
    · rw [if_pos h5] at hRawCap
      omega
    · rw [if_neg (by omega : K.card ≠ 5)] at hRawCap
      omega
  · intro hk5 hZpos
    change K.card = 5 at hk5
    change Z.Nonempty at hZpos
    have hZcard := card_pos.mpr hZpos
    rw [if_pos hk5] at hRawCap
    change δ = (J ∩ Z).card
    omega
  · intro hk6
    change K.card = 6 at hk6
    change Z ⊆ J
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    omega

#print axioms rank_twelve_no_p_seven_bare_mixed_leaf_terminal_with_isolate_deficit

open Classical in
theorem rank_twelve_no_p_seven_bare_mixed_leaf_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    let Z := U.filter (fun y => bareContacts G H y = 0)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ v ∈ J ∧ u ∉ J ∧
      J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u,
          (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 9 ≤
        2 * (J ∩ U).card ∧
      88 ≤ (∑ x ∈ J, bareDegree G x) ∧
      (∑ x ∈ J, bareDegree G x) ≤ 89 ∧
      ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) ∧ Z.card ≤ 1 ∧
      ((J ∩ U).card = 5 → (∑ x ∈ J, bareDegree G x) ≤
        88 + ∑ x ∈ J ∩ H, (7 - spokes G H x)) ∧
      (Z.Nonempty → (∑ x ∈ J, bareDegree G x) = 88) := by
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hBudget,h88,h89,hk,hZ,hDef,hIso,_,_⟩ :=
    rank_twelve_no_p_seven_bare_mixed_leaf_terminal_with_isolate_deficit ctx hH hAlpha hP hCount hu hu8 hv hv8 huv
  exact ⟨J,hJ,hLocal,hvJ,huJ,hn,ht,hr,hBudget,h88,h89,hk,hZ,hDef,hIso⟩

#print axioms rank_twelve_no_p_seven_bare_mixed_leaf_terminal

open Classical in
theorem rank_twelve_no_p_seven_mixed_isolates_and_pairs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    (U.filter (fun y => bareContacts G H y = 0)).card ≤ 1 ∧
    (∀ x ∈ U, ∀ y ∈ U, Bare G x y → ∀ a ∈ U, ∀ b ∈ U, Bare G a b →
      ({x,y} : Finset (Fin 67)) = {a,b}) := by
  let U := H.filter fun y => spokes G H y = 8
  have hU : U.card = 7 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  obtain ⟨v,hv,u,hu,hvu⟩ := rank_twelve_no_p_seven_has_bare_mixed_edge ctx hH hAlpha hP hCount
  have huv : Bare G u v := RankTwelveCrossing.flipBare hvu
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  obtain ⟨hvH,hvU⟩ := mem_sdiff.mp hv
  have hv8 : spokes G H v ≠ 8 := fun he => hvU (mem_filter.mpr ⟨hvH,he⟩)
  obtain ⟨J,hJ,_,_,huJ,_,_,_,_,_,_,hk,hZ,_,_⟩ :=
    rank_twelve_no_p_seven_bare_mixed_leaf_terminal ctx hH hAlpha hP hCount
      huH hu8 hvH hv8 huv
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hUnique (a b c : Fin 67) (ha : a ∈ U) (hb : b ∈ H) (hc : c ∈ H)
      (hab : Bare G a b) (hac : Bare G a c) : b = c := by
    by_contra hn
    have hh : ({b,c} : Finset (Fin 67)) ⊆ H.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨hb,hab⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hc,hac⟩))
    have hCard := card_le_card hh
    rw [card_pair hn] at hCard
    change 2 ≤ bareContacts G H a at hCard
    have := rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP (hUH ha) (mem_filter.mp ha).2
    omega
  let O := (U \ J).erase u
  have hO : O.card ≤ 1 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU] at hh
    change ((U \ J).erase u).card ≤ 1
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hu,huJ⟩)]
    change ((U \ J).card - 1) ≤ 1
    change (J ∩ U).card = 5 ∨ (J ∩ U).card = 6 at hk
    rcases hk with hk | hk <;> omega
  have hOmit (a b : Fin 67) (ha : a ∈ U) (hb : b ∈ U) (hab : Bare G a b) :
      ∃ c ∈ O, c ∈ ({a,b} : Finset (Fin 67)) := by
    have han : a ≠ u := by
      intro he
      subst a
      exact hvU ((hUnique u b v hu (hUH hb) hvH hab huv) ▸ hb)
    have hbn : b ≠ u := by
      intro he
      subst b
      exact hvU ((hUnique u a v hu (hUH ha) hvH (hRev hab) huv) ▸ ha)
    by_cases haJ : a ∈ J
    · have hbJ : b ∉ J := fun h => hJ haJ h hab.1.ne hab.1
      exact ⟨b,mem_erase.mpr ⟨hbn,mem_sdiff.mpr ⟨hb,hbJ⟩⟩,by simp⟩
    · exact ⟨a,mem_erase.mpr ⟨han,mem_sdiff.mpr ⟨ha,haJ⟩⟩,by simp⟩
  refine ⟨hZ,?_⟩
  intro x hx y hy hxy a ha b hb hab
  obtain ⟨c,hc,hcxy⟩ := hOmit x y hx hy hxy
  obtain ⟨d,hd,hdab⟩ := hOmit a b ha hb hab
  have he : c = d := by
    by_contra hn
    have hh := card_le_card (insert_subset hc (singleton_subset_iff.mpr hd))
    rw [card_pair hn] at hh
    omega
  subst d
  simp only [mem_insert,mem_singleton] at hcxy hdab
  rcases hcxy with hcxy | hcxy <;> rcases hdab with hdab | hdab
  · subst c
    subst a
    rw [hUnique x y b hx (hUH hy) (hUH hb) hxy hab]
  · subst c
    subst b
    rw [hUnique x y a hx (hUH hy) (hUH ha) hxy (hRev hab),pair_comm]
  · subst c
    subst a
    rw [hUnique y x b hy (hUH hx) (hUH hb) (hRev hxy) hab,pair_comm]
  · subst c
    subst b
    rw [hUnique y x a hy (hUH hx) (hUH ha) (hRev hxy) (hRev hab)]

#print axioms rank_twelve_no_p_seven_mixed_isolates_and_pairs

end Erdos151.Order67.ThirteenHighThirteen
