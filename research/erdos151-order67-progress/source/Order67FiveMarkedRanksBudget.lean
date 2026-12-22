import Order67FiveMarkedRanksFoundation

namespace Erdos151.Order67.FiveMarkedRanks
open ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem isolated_marked_budget_by_count
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H) (huI : u ∉ I) :
    let U := H.filter fun y => spokes G H y = 8
    effective G I + bareContacts G (I \ H) u + (∑ x ∈ I ∩ H, (7 - spokes G H x)) ≤
      5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
        (if spokes G H u = 8 then 2 else 0) := by
  let U := H.filter fun y => spokes G H y = 8
  let V := (U \ I).erase u
  let W := (H \ I).erase u
  let S := I ∩ H
  let q (y : Fin 67) := 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU : U.card ≤ 13 := (card_le_card (show U ⊆ H from filter_subset _ _)).trans_eq hH
  have hV : V ⊆ W := by
    intro y hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    obtain ⟨hyU,hyI⟩ := mem_sdiff.mp hy
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    exact mem_erase.mpr ⟨hne,mem_sdiff.mpr ⟨hyH,hyI⟩⟩
  have hEach (y : Fin 67) (hy : y ∈ V) : q y = 1 := by
    have hyU := (mem_sdiff.mp (mem_erase.mp hy).2).1
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyU
    have hz : bareContacts G S y = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr (fun z hz =>
        hIso y hyH hy8 z (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2.1)
    simp [q,hyU,hz]
  have hSum : (∑ y ∈ V, q y) = V.card := by
    rw [sum_congr rfl hEach,sum_const,smul_eq_mul,mul_one]
  have hLe := sum_le_sum_of_subset_of_nonneg hV (f := q) (fun _ _ _ => Nat.zero_le _)
  have hPart := card_sdiff_add_card_inter U I
  rw [inter_comm U I] at hPart
  have hVcard : V.card + (I ∩ U).card +
      (if spokes G H u = 8 then 1 else 0) = U.card := by
    change ((U \ I).erase u).card + (I ∩ U).card +
      (if spokes G H u = 8 then 1 else 0) = U.card
    by_cases hu8 : spokes G H u = 8
    · have huV : u ∈ U \ I := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hu,hu8⟩,huI⟩
      rw [card_erase_of_mem huV,if_pos hu8]
      have := card_pos.mpr ⟨u,huV⟩
      omega
    · have huV : u ∉ U \ I := fun h => hu8 (mem_filter.mp (mem_sdiff.mp h).1).2
      rw [erase_eq_of_notMem huV,if_neg hu8]
      omega
  have hMain := marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI (le_refl (effective G I))
  change effective G I + U.card + bareContacts G (I \ H) u +
    (∑ x ∈ I ∩ H, (7 - spokes G H x)) + _ + (∑ y ∈ W, q y) ≤
      5 * I.card + 26 + (if spokes G H u = 8 then 1 else 0) + 2 * (I ∩ U).card at hMain
  change _ ≤ 5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card +
    (if spokes G H u = 8 then 2 else 0)
  by_cases hu8 : spokes G H u = 8
  · simp only [if_pos hu8] at hVcard hMain ⊢
    omega
  · simp only [if_neg hu8] at hVcard hMain ⊢
    omega

#print axioms isolated_marked_budget_by_count

open Classical in
theorem isolated_marked_crossing_core
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    effective G I + bareContacts G (I \ H) u + s + δ ≤
      5 * I.card + 3 * (I ∩ H).card + 2 + C := by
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
  have hUH : U ⊆ H := filter_subset _ _
  have hParts : U.card + X.card = 13 := by
    have hh := card_sdiff_of_subset hUH
    change X.card = H.card - U.card at hh
    have hLe := card_le_card hUH
    omega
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
  have hMain := marked_budget_with_shortages hG hNo14 hH hLow hSpokes
    hAlpha hP hI hu huI (le_refl (effective G I))
  rw [if_pos hu8] at hMain
  change effective G I + U.card + r + δ + _ + (∑ y ∈ W, q y) ≤
    5 * I.card + 27 + 2 * (I ∩ U).card at hMain
  rw [hUnion,sum_union hDis,hV] at hMain
  have hBase : effective G I + r + T.card + δ ≤ 5 * I.card + 3 * S.card + 2 + C := by
    omega
  exact hBase


#print axioms isolated_marked_crossing_core

end Erdos151.Order67.FiveMarkedRanks
