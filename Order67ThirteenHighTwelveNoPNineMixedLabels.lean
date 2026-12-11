import Order67ThirteenHighTwelveNoPNineMixedProbe
import Order67ThirteenHighTwelveNoPLargeGradeCaps

/-! The one-unit cone budget sharply limits the grade of its exterior anchor. -/
namespace Erdos151.Order67.NineMixedProbe

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v : Fin 67}

open Classical in
theorem exterior_grade_cap (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) :
    6 ≤ spokes G H v ∧ spokes G H v ≤ 7 ∧ bareDegree G v ≤ 9 + (7 - spokes G H v) := by
  have hB := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hvH
  have hSp := ctx.spokesCap v hvH
  have hShort := K.budget
  have hNum : 8 ≤ (H.filter fun x => spokes G H x = 8).card := by rw [h9]; decide
  have hNo11 (h : bareDegree G v = 11) : spokes G H v ≠ 6 :=
    rank_twelve_no_p_large_excludes_eleven_six ctx hH hAlpha hP (by rw [h9]; decide) hvH h
  have hNoT (h : bareDegree G v = 10) : spokes G H v ≠ 7 :=
    rank_twelve_no_p_large_excludes_ten_seven ctx hH hAlpha hP hNum hvH h
  have hNoQ (h : bareDegree G v = 11) : spokes G H v ≠ 7 :=
    rank_twelve_seven_eleven_impossible ctx hH hAlpha hvH h
  have hNo12 (h : bareDegree G v = 12) : spokes G H v ≤ 4 :=
    rank_twelve_no_p_degree_twelve_spokes_le_four ctx hH hAlpha hP hvH h
  omega

#print axioms exterior_grade_cap

open Classical in
private theorem bare_edge_raw_caps_of_grade (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H) (huv : Bare G u v)
    {δ : ℕ} (hV : bareDegree G v ≤ 9 + δ) :
    88 ≤ (∑ t ∈ K.anchors, bareDegree G t) ∧
      (∑ t ∈ K.anchors, bareDegree G t) ≤ 88 + δ ∧
      (∀ t ∈ K.anchors ∩ H, t ≠ v → 9 - δ ≤ bareDegree G t) ∧
      (∀ t ∉ K.anchors, t ≠ u → bareContacts G K.anchors t ≤ 2 + δ) := by
  let J := K.anchors
  let S := J ∩ H
  let B (t : Fin 67) := if t = v then 9 + δ else 9
  have hvS : v ∈ S := mem_inter.mpr ⟨K.exterior_selected,hvH⟩
  have hCap (t : Fin 67) (ht : t ∈ S) : bareDegree G t ≤ B t := by
    by_cases he : t = v
    · subst t
      simpa [B] using hV
    · have ht8 : spokes G H t = 8 := by
        by_contra hn
        have htX : t ∈ K.anchors ∩ (H \ H.filter (fun x => spokes G H x = 8)) :=
          mem_inter.mpr ⟨(mem_inter.mp ht).1,mem_sdiff.mpr ⟨(mem_inter.mp ht).2,fun h => hn (mem_filter.mp h).2⟩⟩
        exact he (mem_singleton.mp (K.exterior ▸ htX))
      have hB := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP (mem_inter.mp ht).2
      simp only [B,if_neg he]
      omega
  have hBS : (∑ t ∈ S, B t) = 63 + δ := by
    have hForm : B = fun t => 9 + (if t = v then δ else 0) := by
      funext t
      by_cases h : t = v <;> simp [B,h]
    rw [hForm,sum_add_distrib,sum_const,smul_eq_mul,show S.card = 7 from K.width]
    simp [hvS]
  have hUpper := sum_le_sum hCap
  rw [hBS] at hUpper
  have hLow := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hLow
  have hRawCap := ctx.raw_partition_bound J
  change (∑ t ∈ J, bareDegree G t) ≤ 5 * (J \ H).card + ∑ t ∈ S, bareDegree G t at hRawCap
  have hT7 : S.card = 7 := K.width
  have hBound : (∑ t ∈ J, bareDegree G t) ≤ 88 + δ := by omega
  have huvC : 1 ≤ bareContacts G S u := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvS,huv⟩⟩
  have hPart := bareContacts_partition (G := G) (I := J) (H := H) u
  change bareContacts G (J \ H) u + bareContacts G S u = bareContacts G J u at hPart
  have hRet : bareContacts G (J \ H) u = 5 := K.retained
  let E := univ \ J
  let f (t : Fin 67) := bareContacts G J t - 2
  have huE : u ∈ E := mem_sdiff.mpr ⟨mem_univ _,K.omits⟩
  have hu4 : 4 ≤ f u := by dsimp [f]; omega
  have hRaw := bareDegree_sum_eq_effective_add_excess K.indep
  change (∑ t ∈ J, bareDegree G t) = effective G J + ∑ t ∈ E, f t at hRaw
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 K.indep
    (ordinary_local_of_maximum_independent K.indep (K.card.trans hAlpha.symm)) K.card
  have hEx := sum_erase_add E f huE
  have hHighFloor : 63 ≤ ∑ t ∈ S, bareDegree G t := by omega
  change 88 ≤ (∑ t ∈ J, bareDegree G t) ∧
    (∑ t ∈ J, bareDegree G t) ≤ 88 + δ ∧
    (∀ t ∈ S, t ≠ v → 9 - δ ≤ bareDegree G t) ∧
    (∀ t ∉ J, t ≠ u → bareContacts G J t ≤ 2 + δ)
  refine ⟨by omega,hBound,?_,?_⟩
  · intro t ht htV
    have htS : t ∈ S := ht
    have hOther := sum_le_sum (s := S.erase t) (fun j hj => hCap j (mem_of_mem_erase hj))
    have h1 := sum_erase_add S (bareDegree G) htS
    have h2 := sum_erase_add S B htS
    rw [hBS,show B t = 9 by simp [B,htV]] at h2
    omega
  · intro t ht htu
    have htE : t ∈ E.erase u := mem_erase.mpr ⟨htu,mem_sdiff.mpr ⟨mem_univ _,ht⟩⟩
    have h := single_le_sum (s := E.erase u) (f := f) (fun _ _ => Nat.zero_le _) htE
    change bareContacts G J t - 2 ≤ _ at h
    omega

open Classical in
theorem bare_edge_raw_caps (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let δ := 7 - spokes G H v
    88 ≤ (∑ t ∈ K.anchors, bareDegree G t) ∧
      (∑ t ∈ K.anchors, bareDegree G t) ≤ 88 + δ ∧
      (∀ t ∈ K.anchors ∩ H, t ≠ v → 9 - δ ≤ bareDegree G t) ∧
      (∀ t ∉ K.anchors, t ≠ u → bareContacts G K.anchors t ≤ 2 + δ) :=
  K.bare_edge_raw_caps_of_grade ctx hH hAlpha hP hvH huv (K.exterior_grade_cap ctx hH hAlpha hP h9 hvH hv8).2.2

open Classical in
theorem bare_edge_no_low_excess (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (huH : u ∈ H) (hvH : v ∈ H)
    (huv : Bare G u v) (hv9 : bareDegree G v ≤ 9) (l : Fin 67) (hl : l ∉ H) :
    bareContacts G K.anchors l ≤ 2 := by
  by_cases hJ : l ∈ K.anchors
  · have hEmpty : K.anchors.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr
      (fun y hy hly => K.indep hJ hy hly.1.ne hly.1)
    change (K.anchors.filter (Bare G l)).card ≤ 2
    rw [hEmpty,card_empty]
    decide
  · have h := (K.bare_edge_raw_caps_of_grade ctx hH hAlpha hP hvH huv (δ := 0) hv9).2.2.2
      l hJ (fun h => hl (h.symm ▸ huH))
    simpa using h

#print axioms bare_edge_raw_caps
#print axioms bare_edge_no_low_excess

open Classical in
theorem bare_edge_selected_pair_grade (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v)
    {t : Fin 67} (ht : t ∈ K.anchors ∩ H) (htv : t ≠ v) : 18 ≤ bareDegree G v + bareDegree G t := by
  let J := K.anchors
  let S := J ∩ H
  have hvS : v ∈ S := mem_inter.mpr ⟨K.exterior_selected,hvH⟩
  have htS : t ∈ S := ht
  have hvErase : v ∈ S.erase t := mem_erase.mpr ⟨htv.symm,hvS⟩
  have hCap (x : Fin 67) (hx : x ∈ (S.erase t).erase v) : bareDegree G x ≤ 9 := by
    obtain ⟨hxv,hxS⟩ := mem_erase.mp hx
    have hxJH := mem_inter.mp (mem_of_mem_erase hxS)
    have hx8 : spokes G H x = 8 := by
      by_contra hn
      have hX : x ∈ K.anchors ∩ (H \ H.filter (fun x => spokes G H x = 8)) :=
        mem_inter.mpr ⟨hxJH.1,mem_sdiff.mpr ⟨hxJH.2,fun h => hn (mem_filter.mp h).2⟩⟩
      exact hxv (mem_singleton.mp (K.exterior ▸ hX))
    have hB := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hxJH.2
    omega
  have hUpper := sum_le_sum (s := (S.erase t).erase v) (g := fun _ => 9) hCap
  rw [sum_const,smul_eq_mul,card_erase_of_mem hvErase,card_erase_of_mem htS,show S.card = 7 from K.width] at hUpper
  have hSum := sum_erase_add S (bareDegree G) htS
  have hSum' := sum_erase_add (S.erase t) (bareDegree G) hvErase
  have hRaw := (K.bare_edge_raw_caps ctx hH hAlpha hP h9 hvH hv8 huv).1
  change 88 ≤ ∑ x ∈ J, bareDegree G x at hRaw
  have hLow := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hLow
  have hS7 : S.card = 7 := K.width
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  omega

#print axioms bare_edge_selected_pair_grade

open Classical in
theorem bare_edge_low_grade_eight_count (K : NineMixedProbe G H u v)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h9 : (H.filter fun x => spokes G H x = 8).card = 9)
    (hvH : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    ((K.anchors ∩ H).filter (fun x => spokes G H x = 8 ∧ bareDegree G x ≤ 8)).card ≤ 7 - spokes G H v := by
  let J := K.anchors
  let S := J ∩ H
  let W := S.filter (fun x => spokes G H x = 8 ∧ bareDegree G x ≤ 8)
  let δ := 7 - spokes G H v
  let g (x : Fin 67) := if x ∈ W then 1 else 0
  have hvS : v ∈ S := mem_inter.mpr ⟨K.exterior_selected,hvH⟩
  have hCap (x : Fin 67) (hx : x ∈ S) : bareDegree G x + g x ≤ 9 + if x = v then δ else 0 := by
    by_cases he : x = v
    · subst x
      have hvW : v ∉ W := fun h => hv8 (mem_filter.mp h).2.1
      simpa [g,hvW,δ] using (K.exterior_grade_cap ctx hH hAlpha hP h9 hvH hv8).2.2
    · have hx8 : spokes G H x = 8 := by
        by_contra hn
        have hX : x ∈ K.anchors ∩ (H \ H.filter (fun t => spokes G H t = 8)) :=
          mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_sdiff.mpr ⟨(mem_inter.mp hx).2,fun h => hn (mem_filter.mp h).2⟩⟩
        exact he (mem_singleton.mp (K.exterior ▸ hX))
      have hB := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP (mem_inter.mp hx).2
      by_cases h : x ∈ W
      · have h8 := (mem_filter.mp h).2.2
        simp only [g,if_pos h,if_neg he]
        omega
      · simp only [g,if_neg h,if_neg he]
        omega
  have hUpper := sum_le_sum hCap
  have hSumG : (∑ x ∈ S, g x) = W.card := by
    dsimp [g]
    rw [sum_boole,filter_mem_eq_inter,inter_eq_right.mpr (show W ⊆ S from filter_subset _ _)]
    rfl
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,show S.card = 7 from K.width,hSumG] at hUpper
  have hDelta : (∑ x ∈ S, if x = v then δ else 0) = δ := by simp [hvS]
  rw [hDelta] at hUpper
  have hRaw := (K.bare_edge_raw_caps ctx hH hAlpha hP h9 hvH hv8 huv).1
  change 88 ≤ ∑ x ∈ J, bareDegree G x at hRaw
  have hSize := (card_sdiff_add_card_inter J H).trans K.card
  change (J \ H).card + S.card = 12 at hSize
  have hS7 : S.card = 7 := K.width
  have hRawCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  change W.card ≤ δ
  omega

#print axioms bare_edge_low_grade_eight_count
end Erdos151.Order67.NineMixedProbe
