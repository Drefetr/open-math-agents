import Order67PEmptyGradeCaps
import Order67ThirteenHighThirteenPEmptyRetention
import Order67PEmptyQualifyingTerminal

/-! Exact terminal counts at a mixed edge with ten eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_ten_mixed_terminal_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      v ∈ J ∧ u ∉ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ (J ∩ U).card = 6 ∧
        bareContacts G (J \ H) u = 5 ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) = 0 ∧ bareRemainingExcess G H J u = 0 := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨hGrade,hNear⟩ := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP (by rw [hTotal]; decide)
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hn10,hn13,ht,hr⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv huv
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) u
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  let E := bareRemainingExcess G H J u
  have hRaw := noP_double_raw_grade_budget (I := J) hG hNo14 hH hLow hSpokes hAlpha hP hGrade hNear
  change 2 * B + 2 * k ≤ 10 * J.card + 10 * S.card + δ at hRaw
  change 17 ≤ J.card + r at hr
  change S.card + 17 ≤ 2 * J.card at ht
  have hCenter := effective_add_center_excess_le_raw (H := H) hJ huJ
  change effective G J + (r - 2) ≤ B at hCenter
  have hV : v ∉ J ∩ U := fun h => hv8 (mem_filter.mp (mem_inter.mp h).2).2
  have hk : k + 1 ≤ S.card := by
    have hSub : insert v (J ∩ U) ⊆ S := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_inter.mpr ⟨hvJ,hv⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
    have hC := card_le_card hSub
    rw [card_insert_of_notMem hV] at hC
    exact hC
  have hUM : U.card = 10 := hTotal
  have budget (f : ℕ) (hf : f ≤ effective G J) :
      f + 10 + r + δ + E ≤ 5 * J.card + 27 + 2 * k := by
    have hm := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hu hu8 huJ hf
    change f + U.card + r + δ + E ≤ 5 * J.card + 27 + 2 * k at hm
    rw [hUM] at hm
    exact hm
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have := budget 63 hf
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have := budget 74 hf
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have hm := budget 84 hf
    have ht7 : S.card = 7 := by omega
    have hk6 : k = 6 := by omega
    have hr5 : r = 5 := by omega
    have hδ : δ = 0 := by omega
    have hE : E = 0 := by omega
    exact ⟨J,hJ,hLocal,hvJ,huJ,h,ht7,hk6,hr5,hδ,hE⟩
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    have := budget 95 hf
    omega

#print axioms noP_ten_mixed_terminal_profile

open Classical in
theorem noP_ten_mixed_terminal_other_highs_saturated
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hSize : J.card = 12)
    (hRetain : 5 ≤ bareContacts G (J \ H) u)
    (hK : (J ∩ H.filter (fun y => spokes G H y = 8)).card ≤ 6) :
    ∀ y ∈ (H \ J).erase u,
      (if spokes G H y = 8 then 1 else 2) ≤ bareContacts G (J ∩ H) y := by
  let U := H.filter fun y => spokes G H y = 8
  let Y := (H \ J).erase u
  let short (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal hSize
  have hBudget := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP
    hJ hu huJ hFloor
  change 84 + U.card + bareContacts G (J \ H) u + _ + _ + (∑ y ∈ Y, short y) ≤
    5 * J.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (J ∩ U).card at hBudget
  have huCount : U.card = 10 := hTotal
  rw [huCount, hSize, if_pos hu8] at hBudget
  change (J ∩ U).card ≤ 6 at hK
  intro y hy
  have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hZero : short y = 0 := by
    have hLe := single_le_sum (s := Y) (f := short) (fun _ _ => Nat.zero_le _) hy
    omega
  by_cases h8 : spokes G H y = 8
  · have hyU : y ∈ U := mem_filter.mpr ⟨hyH,h8⟩
    simp only [short, if_pos hyU] at hZero
    rw [if_pos h8]
    omega
  · have hyU : y ∉ U := fun h => h8 (mem_filter.mp h).2
    simp only [short, if_neg hyU, Nat.sub_zero] at hZero
    rw [if_neg h8]
    omega

#print axioms noP_ten_mixed_terminal_other_highs_saturated

open Classical in
theorem noP_ten_mixed_edge_gives_leaves_at_other_centres
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    spokes G H v = 7 ∧ ∀ y ∈ H \ U, y ≠ v → ∃ w ∈ U, Bare G y w := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hSize,hWidth,hK,hRetain,hDelta,_⟩ :=
    noP_ten_mixed_terminal_profile hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv
  have hvS : v ∈ J ∩ H := mem_inter.mpr ⟨hvJ,hv⟩
  have hvNot : v ∉ U := fun h => hv8 (mem_filter.mp h).2
  have hv7 : spokes G H v = 7 := by
    have hDef := single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hvS
    have hsp := hSpokes v hv
    omega
  refine ⟨hv7, ?_⟩
  have hPartition : (J ∩ H) \ U = {v} := by
    have hEq : (J ∩ H) ∩ U = J ∩ U := by
      ext x
      simp only [U, mem_inter, mem_filter]
      tauto
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    change (J ∩ U).card = 6 at hK
    rw [hEq, hWidth, hK] at hPart
    have hSingle : ({v} : Finset (Fin 67)) ⊆ (J ∩ H) \ U :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hvS,hvNot⟩)
    exact (eq_of_subset_of_card_le hSingle (by simp only [card_singleton]; omega)).symm
  intro y hy hyv
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
  have hyJ : y ∉ J := by
    intro h
    have hyS : y ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hyH⟩,hyU⟩
    rw [hPartition] at hyS
    exact hyv (mem_singleton.mp hyS)
  have hy8 : spokes G H y ≠ 8 := fun h => hyU (mem_filter.mpr ⟨hyH,h⟩)
  have hyNe : y ≠ u := fun he => hyU (he.symm ▸ mem_filter.mpr ⟨hu,hu8⟩)
  have hSat := noP_ten_mixed_terminal_other_highs_saturated hG hNo14 hH hLow hSpokes hAlpha hP
    hTotal hu hu8 huJ hJ hLocal hSize (by omega) (by omega) y
      (mem_erase.mpr ⟨hyNe,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩)
  rw [if_neg hy8] at hSat
  by_contra! hNone
  have hOnly : (J ∩ H).filter (Bare G y) ⊆ {v} := by
    intro x hx
    obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
    have hxU : x ∉ U := fun h => hNone x h hyx
    have hx' : x ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hxS,hxU⟩
    simpa only [hPartition] using hx'
  have hOne := card_le_card hOnly
  rw [card_singleton] at hOne
  change bareContacts G (J ∩ H) y ≤ 1 at hOne
  omega

#print axioms noP_ten_mixed_edge_gives_leaves_at_other_centres

open Classical in
theorem noP_ten_mixed_edge_all_centres_have_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∀ y ∈ H \ U, spokes G H y = 7 ∧ ∃ w ∈ U, Bare G y w := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  have hvX : v ∈ X := mem_sdiff.mpr ⟨hv,fun h => hv8 (mem_filter.mp h).2⟩
  have hUsub : U ⊆ H := filter_subset _ _
  have hX : X.card = 3 := by
    change (H \ U).card = 3
    rw [card_sdiff_of_subset hUsub,hH,show U.card = 10 from hTotal]
  have hSeed := noP_ten_mixed_edge_gives_leaves_at_other_centres
    hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv
  have hAt (y : Fin 67) (hy : y ∈ X) (w : Fin 67) (hw : w ∈ U) (hyw : Bare G y w) :=
    noP_ten_mixed_edge_gives_leaves_at_other_centres hG hNo14 hH hLow hSpokes hAlpha hP hTotal
      (mem_filter.mp hw).1 (mem_filter.mp hw).2 (mem_sdiff.mp hy).1
      (fun he => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,he⟩)) hyw.1.symm
  change ∀ y ∈ X, spokes G H y = 7 ∧ ∃ w ∈ U, Bare G y w
  intro y hy
  by_cases he : y = v
  · subst y
    have hNonempty : (X.erase v).Nonempty := by
      apply card_pos.mp
      rw [card_erase_of_mem hvX,hX]
      decide
    obtain ⟨z,hz⟩ := hNonempty
    obtain ⟨hzv,hzX⟩ := mem_erase.mp hz
    obtain ⟨w,hw,hzw⟩ := hSeed.2 z hzX hzv
    exact ⟨hSeed.1,(hAt z hzX w hw hzw).2 v hvX hzv.symm⟩
  · obtain ⟨w,hw,hyw⟩ := hSeed.2 y hy he
    exact ⟨(hAt y hy w hw hyw).1,w,hw,hyw⟩

#print axioms noP_ten_mixed_edge_all_centres_have_leaves

open Classical in
theorem noP_ten_leaf_terminal_selects_other_centres_leaves
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : Bare G u v) :
    let U := H.filter fun y => spokes G H y = 8
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧
      (J ∩ H) \ U = {v} ∧ (J ∩ U).card = 6 ∧ J.card = 12 ∧
      ∀ x ∈ U, ∀ y ∈ H \ U, y ≠ v → Bare G x y → x ∈ J := by
  let U := H.filter fun y => spokes G H y = 8
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hSize,hWidth,hK,hRetain,_,_⟩ :=
    noP_ten_mixed_terminal_profile hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv.1
  have hPartition : (J ∩ H) \ U = {v} := by
    have hEq : (J ∩ H) ∩ U = J ∩ U := by
      ext x
      simp only [U,mem_inter,mem_filter]
      tauto
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    change (J ∩ U).card = 6 at hK
    rw [hEq,hWidth,hK] at hPart
    have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
    have hSub : ({v} : Finset (Fin 67)) ⊆ (J ∩ H) \ U :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,hvU⟩)
    exact (eq_of_subset_of_card_le hSub (by simp only [card_singleton]; omega)).symm
  refine ⟨J,hJ,hLocal,hPartition,hK,hSize,?_⟩
  intro x hx y hy hyv hxy
  obtain ⟨hxH,hx8⟩ := mem_filter.mp hx
  obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hy
  have hyJ : y ∉ J := by
    intro h
    have hMem : y ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hyH⟩,hyU⟩
    rw [hPartition] at hMem
    exact hyv (mem_singleton.mp hMem)
  have hUnique (z : Fin 67) (hz : z ∈ H) (hxz : G.Adj x z) : z = y :=
    noP_bare_high_neighbor_is_sole_ordinary_high_neighbor hG hNo14 hH hLow hSpokes hAlpha hP
      hxH hx8 hyH hxy z hz hxz
  have hxNe : x ≠ u := by
    intro h
    subst x
    exact hyv (noP_bare_high_neighbor_is_sole_ordinary_high_neighbor
      hG hNo14 hH hLow hSpokes hAlpha hP hu hu8 hv huv y hyH hxy.1)
  by_contra hxJ
  have hSat := noP_ten_mixed_terminal_other_highs_saturated hG hNo14 hH hLow hSpokes hAlpha hP
    hTotal hu hu8 huJ hJ hLocal hSize (by omega) (by omega) x
      (mem_erase.mpr ⟨hxNe,mem_sdiff.mpr ⟨hxH,hxJ⟩⟩)
  rw [if_pos hx8] at hSat
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < bareContacts G (J ∩ H) x by omega)
  obtain ⟨hzS,hxz⟩ := mem_filter.mp hz
  exact hyJ ((hUnique z (mem_inter.mp hzS).2 hxz.1) ▸ (mem_inter.mp hzS).1)

#print axioms noP_ten_leaf_terminal_selects_other_centres_leaves

/-- The leaf bounds at the three centres force two leaves at each centre. -/
theorem ten_eight_spoke_three_centre_leaf_arithmetic
    {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c)
    (ha3 : a ≤ 3) (hb3 : b ≤ 3) (hc3 : c ≤ 3)
    (hA : a + b + c ≤ 2 + 2 * a)
    (hB : a + b + c ≤ 2 + 2 * b)
    (hC : a + b + c ≤ 2 + 2 * c)
    (ab ac bc : Bool) (hTriangle : ¬ (ab = true ∧ ac = true ∧ bc = true))
    (hab : 2 ≤ a + ab.toNat ∧ 2 ≤ b + ab.toNat)
    (hac : 2 ≤ a + ac.toNat ∧ 2 ≤ c + ac.toNat)
    (hbc : 2 ≤ b + bc.toNat ∧ 2 ≤ c + bc.toNat) :
    a = 2 ∧ b = 2 ∧ c = 2 := by
  cases ab <;> cases ac <;> cases bc <;> simp_all <;> omega

#print axioms ten_eight_spoke_three_centre_leaf_arithmetic

open Classical in
theorem noP_ten_other_centre_leaf_count
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hTotal : (H.filter (fun y => spokes G H y = 8)).card = 10)
    {u v y : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    (hv : v ∈ H) (hv8 : spokes G H v ≠ 8) (huv : G.Adj u v)
    (hy : y ∈ H) (hy8 : spokes G H y ≠ 8) (hyv : y ≠ v) :
    let U := H.filter fun z => spokes G H z = 8
    2 ≤ (U.filter (Bare G y)).card + (if Bare G y v then 1 else 0) := by
  let U := H.filter fun z => spokes G H z = 8
  obtain ⟨J,hJ,hLocal,hvJ,huJ,hSize,hWidth,hK,hRetain,_,_⟩ :=
    noP_ten_mixed_terminal_profile hG hNo14 hH hLow hSpokes hAlpha hP hTotal hu hu8 hv hv8 huv
  let S := J ∩ H
  have hPart : S \ U = {v} := by
    have hEq : S ∩ U = J ∩ U := by
      ext x
      simp only [S,U,mem_inter,mem_filter]
      tauto
    have hCount := card_sdiff_add_card_inter S U
    rw [hEq] at hCount
    change S.card = 7 at hWidth
    change (J ∩ U).card = 6 at hK
    have hvU : v ∉ U := fun h => hv8 (mem_filter.mp h).2
    have hSub : ({v} : Finset (Fin 67)) ⊆ S \ U :=
      singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_inter.mpr ⟨hvJ,hv⟩,hvU⟩)
    exact (eq_of_subset_of_card_le hSub (by simp only [card_singleton]; omega)).symm
  have hyJ : y ∉ J := by
    intro h
    have hMem : y ∈ S \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hy⟩,fun h => hy8 (mem_filter.mp h).2⟩
    rw [hPart] at hMem
    exact hyv (mem_singleton.mp hMem)
  have hyu : y ≠ u := fun he => hy8 (he.symm ▸ hu8)
  have hSat := noP_ten_mixed_terminal_other_highs_saturated hG hNo14 hH hLow hSpokes hAlpha hP
    hTotal hu hu8 huJ hJ hLocal hSize (by omega) (by omega) y
      (mem_erase.mpr ⟨hyu,mem_sdiff.mpr ⟨hy,hyJ⟩⟩)
  rw [if_neg hy8] at hSat
  let leaves := U.filter (Bare G y)
  change 2 ≤ leaves.card + (if Bare G y v then 1 else 0)
  have hCover : S.filter (Bare G y) ⊆ (if Bare G y v then insert v leaves else leaves) := by
    intro x hx
    obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
    by_cases hxU : x ∈ U
    · have hm : x ∈ leaves := mem_filter.mpr ⟨hxU,hyx⟩
      split_ifs
      · exact mem_insert_of_mem hm
      · exact hm
    · have hm : x ∈ S \ U := mem_sdiff.mpr ⟨hxS,hxU⟩
      rw [hPart] at hm
      obtain rfl := mem_singleton.mp hm
      simp [hyx]
  have hC := card_le_card hCover
  change bareContacts G S y ≤ _ at hC
  change 2 ≤ bareContacts G S y at hSat
  by_cases hEdge : Bare G y v
  · rw [if_pos hEdge] at hC ⊢
    exact hSat.trans (hC.trans (card_insert_le _ _))
  · rw [if_neg hEdge] at hC ⊢
    omega

#print axioms noP_ten_other_centre_leaf_count

end Erdos151.Order67.ThirteenHighThirteen
