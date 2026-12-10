import Order67PEmptyEightIsolatedGrade
import Order67ThirteenHighThirteenPSevenSupport

/-! Refined crossing accounting for near-spoke sets in the isolated branch. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_eight_isolated_marked_crossing_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    (effective G I + bareContacts G (I \ H) u + s + δ ≤
      5 * I.card + 3 * (I ∩ H).card + 2 + C) ∧
      C ≤ min (2 * (5 - s)) (s + 2 * δ) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := I ∩ H
  let T := I ∩ X
  let Y := X \ I
  let V := (U \ I).erase u
  let W := (H \ I).erase u
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let r := bareContacts G (I \ H) u
  let C := ∑ y ∈ Y, min (bareContacts G S y) 2
  have hU : U.card = 8 := hCount
  have hUH : U ⊆ H := filter_subset _ _
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset hUH,hH,hU]
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have hUnion : W = V ∪ Y := by
    ext y
    simp only [W,V,Y,X,mem_erase,mem_sdiff,mem_union]
    constructor
    · intro ⟨hyu,hyH,hyI⟩
      by_cases hyU : y ∈ U
      · exact Or.inl ⟨hyu,hyU,hyI⟩
      · exact Or.inr ⟨⟨hyH,hyU⟩,hyI⟩
    · rintro (⟨hyu,hyU,hyI⟩ | ⟨⟨hyH,hyU⟩,hyI⟩)
      · exact ⟨hyu,hUH hyU,hyI⟩
      · exact ⟨fun e => hyU (e.symm ▸ huU),hyH,hyI⟩
  have hDis : Disjoint V Y := disjoint_left.mpr fun y hy hy' =>
    (mem_sdiff.mp (mem_sdiff.mp hy').1).2 (mem_sdiff.mp (mem_erase.mp hy).2).1
  have hOne (y : Fin 67) (hy : y ∈ V) : q y = 1 := by
    have hyU := (mem_sdiff.mp (mem_erase.mp hy).2).1
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    have hz : bareContacts G S y = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun z hz =>
        hIso y hyH hy8 z (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1)
    simp [q,hyU,hz]
  have hV : (∑ y ∈ V, q y) = V.card := by
    rw [sum_congr rfl hOne,sum_const,smul_eq_mul,mul_one]
  have hQ : (∑ y ∈ Y, q y) + C = 2 * Y.card := by
    change (∑ y ∈ Y, q y) + (∑ y ∈ Y, min (bareContacts G S y) 2) = _
    rw [← sum_add_distrib]
    calc
      _ = ∑ y ∈ Y, (2 : ℕ) := by
        apply sum_congr rfl
        intro y hy
        have hyU := (mem_sdiff.mp (mem_sdiff.mp hy).1).2
        simp only [q,if_neg hyU,Nat.sub_zero]
        omega
      _ = _ := by simp [Nat.mul_comm]
  have hPartV : V.card + (I ∩ U).card + 1 = U.card := by
    have hp := card_sdiff_add_card_inter U I
    rw [inter_comm U I] at hp
    have hm : u ∈ U \ I := mem_sdiff.mpr ⟨huU,huI⟩
    change ((U \ I).erase u).card + (I ∩ U).card + 1 = U.card
    rw [card_erase_of_mem hm]
    have := card_pos.mpr ⟨u,hm⟩
    omega
  have hPartY : Y.card + T.card = X.card := by
    simpa only [Y,T,inter_comm X I] using card_sdiff_add_card_inter X I
  have hPartS : S.card = (I ∩ U).card + T.card := by
    have hT : S \ U = T := by
      ext y
      simp only [S,T,X,mem_inter,mem_sdiff]
      tauto
    have hInt : S ∩ U = I ∩ U := by
      ext y
      simp only [S,U,mem_filter,mem_inter]
      tauto
    have hp := card_sdiff_add_card_inter S U
    rw [hT,hInt] at hp
    omega
  have hMain := noP_marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI (le_refl (effective G I))
  rw [if_pos hu8] at hMain
  change effective G I + U.card + r + δ + _ + (∑ y ∈ W, q y) ≤
    5 * I.card + 27 + 2 * (I ∩ U).card at hMain
  rw [hUnion,sum_union hDis,hV] at hMain
  have hBase : effective G I + r + T.card + δ ≤ 5 * I.card + 3 * S.card + 2 + C := by
    omega
  change _ ∧ C ≤ min (2 * (5 - T.card)) (T.card + 2 * δ)
  refine ⟨hBase,?_⟩
  apply le_min
  · omega
  · have hBound : C ≤ ∑ y ∈ Y, bareContacts G T y := by
      apply sum_le_sum
      intro y hy
      have hSub : S.filter (Bare G y) ⊆ T.filter (Bare G y) := by
        intro x hx
        obtain ⟨hxS,hyx⟩ := mem_filter.mp hx
        obtain ⟨hxI,hxH⟩ := mem_inter.mp hxS
        have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
        have hxU : x ∉ U := fun h =>
          hIso x hxH (mem_filter.mp h).2 y hyH hyx.1.symm
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxI,mem_sdiff.mpr ⟨hxH,hxU⟩⟩,hyx⟩
      exact (min_le_left _ _).trans (card_le_card hSub)
    rw [sum_bareContacts_comm] at hBound
    have hEach (x : Fin 67) (hx : x ∈ T) :
        bareContacts G Y x ≤ 1 + 2 * (7 - spokes G H x) := by
      obtain ⟨hxH,hxU⟩ := mem_sdiff.mp (mem_inter.mp hx).2
      have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
      have hs : Y ⊆ H := fun y hy => (mem_sdiff.mp (mem_sdiff.mp hy).1).1
      exact (card_le_card (filter_subset_filter (Bare G x) hs)).trans
        (noP_eight_isolated_X_high_contacts_le hG hNo14 hH hLow hSpokes hAlpha hP
          hCount hIso hxH hx8)
    have hTotal := sum_le_sum hEach
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at hTotal
    have hTS : T ⊆ S := fun x hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
    have hDef := sum_le_sum_of_subset_of_nonneg hTS (f := fun x => 7 - spokes G H x)
      (fun _ _ _ => Nat.zero_le _)
    change _ ≤ δ at hDef
    omega

#print axioms noP_eight_isolated_marked_crossing_budget

theorem eight_isolated_local_twelve_crossing_arithmetic
    {t s r δ C B : ℕ} (ht : t ≤ 8) (hs : s ≤ 5) (hr : 4 ≤ r)
    (hRawFloor : 84 + (r - 2) ≤ B)
    (hRawCap : B + t ≤ 60 + 4 * t + s)
    (hEff : 84 + r + s + δ ≤ 62 + 3 * t + C)
    (hCross : C ≤ min (2 * (5 - s)) (s + 2 * δ)) :
    t = 8 ∧ s = 2 ∧ r = 4 ∧ δ = 2 ∧ C = 6 ∧ B = 86 := by
  have hCapacity := hCross.trans (min_le_left _ _)
  have hSupply := hCross.trans (min_le_right _ _)
  interval_cases s <;> norm_num at * <;> omega

#print axioms eight_isolated_local_twelve_crossing_arithmetic

open Classical in
theorem noP_eight_isolated_local_twelve_crossing_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI12 : I.card = 12)
    (ht : (I ∩ H).card ≤ 8) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hr : 4 ≤ bareContacts G (I \ H) u) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    (I ∩ H).card = 8 ∧ (I ∩ X).card = 2 ∧
      bareContacts G (I \ H) u = 4 ∧
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 2 ∧
      (∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2) = 6 ∧
      (∑ x ∈ I, bareDegree G x) = 86 := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := I ∩ H
  let T := I ∩ X
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let C := ∑ y ∈ X \ I, min (bareContacts G S y) 2
  have hU : U.card = 8 := hCount
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,hU]
  have hs : T.card ≤ 5 := (card_le_card inter_subset_right).trans_eq hX
  have hST : (I ∩ U).card + T.card = S.card := by
    have hT : S \ U = T := by
      ext y
      simp only [S,T,X,mem_inter,mem_sdiff]
      tauto
    have hInt : S ∩ U = I ∩ U := by
      ext y
      simp only [S,U,mem_inter,mem_filter]
      tauto
    have hp := card_sdiff_add_card_inter S U
    rw [hT,hInt] at hp
    omega
  have hGrade := noP_eight_isolated_bare_degree_le_nine
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  have hRaw := isolated_raw_with_selected_U_discount (I := I) hLow hGrade hIso
  change (∑ x ∈ I, bareDegree G x) + (I ∩ U).card ≤ 5 * I.card + 4 * S.card at hRaw
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hEx := effective_add_center_excess_le_raw (H := H) hI huI
  change effective G I + (bareContacts G (I \ H) u - 2) ≤ _ at hEx
  obtain ⟨hEff,hCross⟩ := noP_eight_isolated_marked_crossing_budget
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hI hu hu8 huI
  change effective G I + bareContacts G (I \ H) u + T.card + δ ≤
    5 * I.card + 3 * S.card + 2 + C at hEff
  change C ≤ min (2 * (5 - T.card)) (T.card + 2 * δ) at hCross
  exact eight_isolated_local_twelve_crossing_arithmetic (t := S.card) (s := T.card)
    (δ := δ) (C := C) (B := ∑ x ∈ I, bareDegree G x) ht hs hr
    (by omega) (by omega) (by omega) hCross

#print axioms noP_eight_isolated_local_twelve_crossing_profile

open Classical in
theorem noP_eight_isolated_local_twelve_common_hubs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI12 : I.card = 12)
    (ht : (I ∩ H).card ≤ 8) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hr : 4 ≤ bareContacts G (I \ H) u) :
    ∃ p ∈ H, ∃ q ∈ H, p ≠ q ∧ bareDegree G p = 9 ∧ bareDegree G q = 9 ∧
      spokes G H p = 6 ∧ spokes G H q = 6 ∧
      (H.filter (Bare G p)) = (H.filter (Bare G q)) := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let S := I ∩ H
  let T := I ∩ X
  let Y := X \ I
  let δ := ∑ x ∈ S, (7 - spokes G H x)
  let f (y : Fin 67) := min (bareContacts G S y) 2
  obtain ⟨_,hT2,_,hδ,hC,_⟩ := noP_eight_isolated_local_twelve_crossing_profile
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hI hLocal hI12 ht hu hu8 huI hr
  change (∑ y ∈ Y, f y) = 6 at hC
  change δ = 2 at hδ
  have hU : U.card = 8 := hCount
  have hX : X.card = 5 := by
    change (H \ U).card = 5
    rw [card_sdiff_of_subset (show U ⊆ H from filter_subset _ _),hH,hU]
  have hPart : Y.card + T.card = X.card := by
    simpa only [Y,T,inter_comm X I] using card_sdiff_add_card_inter X I
  have hT : T.card = 2 := hT2
  have hY : Y.card = 3 := by omega
  have hEach (y : Fin 67) (hy : y ∈ Y) : T ⊆ S.filter (Bare G y) := by
    have hSingle := sum_erase_add Y f hy
    have hOther := sum_le_sum (s := Y.erase y) (fun z _ => min_le_right (bareContacts G S z) 2)
    change (∑ z ∈ Y.erase y, f z) ≤ _ at hOther
    rw [sum_const,smul_eq_mul,card_erase_of_mem hy,hY] at hOther
    have hTwo : 2 ≤ (S.filter (Bare G y)).card := by
      change 2 ≤ bareContacts G S y
      have hf : f y ≤ bareContacts G S y := min_le_left _ _
      omega
    have hSub : S.filter (Bare G y) ⊆ T := by
      intro z hz
      obtain ⟨hzS,hyz⟩ := mem_filter.mp hz
      obtain ⟨hzI,hzH⟩ := mem_inter.mp hzS
      have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
      have hzU : z ∉ U := fun h => hIso z hzH (mem_filter.mp h).2 y hyH hyz.1.symm
      exact mem_inter.mpr ⟨hzI,mem_sdiff.mpr ⟨hzH,hzU⟩⟩
    rw [eq_of_subset_of_card_le hSub (by omega)]
  obtain ⟨p,q,hpq,hPair⟩ := card_eq_two.mp hT
  have hp : p ∈ T := by rw [hPair]; simp
  have hq : q ∈ T := by rw [hPair]; simp
  have hTS : T ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
  have hpH := (mem_inter.mp (hTS hp)).2
  have hqH := (mem_inter.mp (hTS hq)).2
  have hRows (x : Fin 67) (hx : x ∈ T) : Y ⊆ H.filter (Bare G x) := by
    intro y hy
    have hyH := (mem_sdiff.mp (mem_sdiff.mp hy).1).1
    have hyx := (mem_filter.mp (hEach y hy hx)).2
    exact mem_filter.mpr ⟨hyH,hyx.1.symm,fun ⟨z,hzx,hzy⟩ => hyx.2 ⟨z,hzy,hzx⟩⟩
  have hGrade := noP_eight_isolated_bare_degree_le_nine
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso
  have hUpper (x : Fin 67) (hx : x ∈ T) : spokes G H x ≤ 6 := by
    have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    have hLe := card_le_card (hRows x hx)
    change Y.card ≤ bareContacts G H x at hLe
    have := hGrade x
    omega
  have hBoth := add_le_sum (s := S) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) (hTS hp) (hTS hq) hpq
  change 7 - spokes G H p + (7 - spokes G H q) ≤ δ at hBoth
  have hp6 : spokes G H p = 6 := by have := hUpper p hp; have := hUpper q hq; omega
  have hq6 : spokes G H q = 6 := by have := hUpper p hp; have := hUpper q hq; omega
  have hExact (x : Fin 67) (hx : x ∈ T) (hx6 : spokes G H x = 6) :
      bareDegree G x = 9 ∧ Y = H.filter (Bare G x) := by
    have hCut := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    have hLe := card_le_card (hRows x hx)
    change Y.card ≤ bareContacts G H x at hLe
    have := hGrade x
    exact ⟨by omega,eq_of_subset_of_card_le (hRows x hx) (by
      change bareContacts G H x ≤ Y.card
      omega)⟩
  obtain ⟨hp9,hpY⟩ := hExact p hp hp6
  obtain ⟨hq9,hqY⟩ := hExact q hq hq6
  exact ⟨p,hpH,q,hqH,hpq,hp9,hq9,hp6,hq6,hpY.symm.trans hqY⟩

#print axioms noP_eight_isolated_local_twelve_common_hubs

end Erdos151.Order67.ThirteenHighThirteen
