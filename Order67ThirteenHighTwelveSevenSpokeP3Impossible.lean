import Order67ThirteenHighTwelveSevenSpokeP3Distinct
import Order67ThirteenHighTwelveSevenSpokeP3TwinLowCrossings

/-! The two double classes and the path cannot fit in a seven-hub graph. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open SevenTenP3Frame (twinResidual)

open Classical in
private theorem p3_shared_endpoint_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (hu : u ∈ univ.map F.isolates) (hv : v ∈ univ.map F.isolates)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v)
    (hUC : (sevenTenP3IsolateClass F u).card = 2) (hVC : (sevenTenP3IsolateClass F v).card = 2)
    (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v)
    (K : F.TwinProbe u) (L : F.TwinProbe v)
    (hZ2 : (twinResidual G H u v).card = 2) (hx : x ∈ twinResidual G H u v)
    (hL : (H \ eightTenHighs G H).filter (Bare G (F.path 0)) = {x})
    (hR : (H \ eightTenHighs G H).filter (Bare G (F.path 2)) = {x}) : False := by
  let P := eightTenHighs G H
  let X := H \ P
  have hxA : Bare G (F.path 0) x := (mem_filter.mp (hL.symm ▸ mem_singleton_self x)).2
  have hxB : Bare G (F.path 2) x := (mem_filter.mp (hR.symm ▸ mem_singleton_self x)).2
  have hLeft : F.path 0 ∈ P.filter (Bare G x) := mem_filter.mpr ⟨F.path_family 0,flipBare hxA⟩
  have hRight : F.path 2 ∈ P.filter (Bare G x) := mem_filter.mpr ⟨F.path_family 2,flipBare hxB⟩
  have hEq : P.filter (Bare G x) = {F.path 0,F.path 2} :=
    Subset.antisymm (F.twin_residual_family_filter hCover hx) (insert_subset hLeft (singleton_subset_iff.mpr hRight))
  have hx2 : bareContacts G (eightTenHighs G H) x = 2 := by
    change (P.filter (Bare G x)).card = 2
    rw [hEq,card_insert_of_notMem (fun h => (by decide : (0 : Fin 3) ≠ 2) (F.path.injective (mem_singleton.mp h))),card_singleton]
  obtain ⟨y,hy,hyx⟩ := exists_mem_ne (by rw [hZ2]; decide : 1 < (twinResidual G H u v).card) x
  have hZ : twinResidual G H u v = {x,y} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy))
    rw [card_insert_of_notMem (fun h => hyx (mem_singleton.mp h).symm),card_singleton,hZ2]
  have hCount := F.endpoint_mate_high_total hu hv hUV K L hZ2 hx hCover hxA
  dsimp only at hCount
  rw [hx2] at hCount
  have hDisj := F.twin_pairs_disjoint hu hv hUV K
  have hEqTotal := F.twin_residual_high_total (x := x) hDisj
  have hTot : bareContacts G H x = 2 + bareContacts G (twinResidual G H u v) x := by
    obtain ⟨h1,h2,_,_⟩ := hCount
    omega
  have hG : 2 ≤ bareContacts G H x ∧ bareContacts G H x ≤ 3 := by
    obtain ⟨_,_,h1,h2⟩ := hCount
    constructor <;> omega
  obtain ⟨hxy,hPure⟩ := F.shared_mate_links_residual ctx hH hAlpha hZ hx hL hTot hG
  have hyX : y ∈ X := (mem_sdiff.mp hy).1
  have hxX : x ∈ X := (mem_sdiff.mp hx).1
  have hyFamily (t : Fin 67) (ht : t ∈ P) : ¬ Bare G y t := by
    intro hyt
    have h := F.twin_residual_family_filter hCover hy (mem_filter.mpr ⟨ht,hyt⟩)
    rw [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl
    · exact hyx (mem_singleton.mp (hL ▸ (show y ∈ (H \ eightTenHighs G H).filter (Bare G (F.path 0)) from mem_filter.mpr ⟨hyX,flipBare hyt⟩)))
    · exact hyx (mem_singleton.mp (hR ▸ (show y ∈ (H \ eightTenHighs G H).filter (Bare G (F.path 2)) from mem_filter.mpr ⟨hyX,flipBare hyt⟩)))
  have hLinks {t : Fin 67} (ht : t ∈ univ.map F.isolates) (htC : (sevenTenP3IsolateClass F t).card = 2) :=
    rank_twelve_eight_ten_isolate_pure_residual_pair ctx hH hAlpha (F.isolates_subset ht) (F.isolate_zero ht)
      hyX (fun h => hyFamily t (F.isolates_subset ht) (flipBare h)) hyFamily
      (fun _ h => F.twin_family_count_of_pair_member htC h)
  have hULink := hLinks hu hUC
  have hVLink := hLinks hv hVC
  have hSwapX : x ∈ twinResidual G H v u := by simpa only [twinResidual,union_comm] using hx
  have huClass : u ∈ sevenTenP3IsolateClass F u := mem_filter.mpr ⟨hu,rfl⟩
  have hvClass : v ∈ sevenTenP3IsolateClass F v := mem_filter.mpr ⟨hv,rfl⟩
  exact rank_twelve_eight_ten_two_pair_cycles_impossible ctx huClass hvClass
    (mem_filter.mp (F.isolates_subset hu)).2.1 (mem_filter.mp (F.isolates_subset hv)).2.1
    K.six_exclusive L.six_exclusive (F.twin_cycle hu hUC) (F.twin_cycle hv hVC) (F.shared_path_cycle hxX hxA hxB)
    (F.twin_cycle_subset u) (F.twin_cycle_subset v) (F.path_cycle_subset (mem_sdiff.mp hxX).1)
    (F.twin_cycles_disjoint hUV hDisj)
    (F.twin_and_path_disjoint hxX (fun h => (mem_sdiff.mp hx).2 (mem_union_left _ h)))
    (F.twin_and_path_disjoint hxX (fun h => (mem_sdiff.mp hx).2 (mem_union_right _ h)))
    (F.shared_cycle_crossings ctx hH hAlpha hu hv hUV K hx hxy hPure (fun t ht => (hULink t ht).1) hVLink)
    (F.shared_cycle_crossings ctx hH hAlpha hv hu hUV.symm L hSwapX hxy hPure (fun t ht => (hVLink t ht).1) hULink)

open Classical in
theorem seven_ten_p3_four_isolates_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : (eightTenHighs G H).card = 7) (F : SevenTenP3Frame G H k) : False := by
  let P := eightTenHighs G H
  obtain ⟨u,hu,v,hv,hUV,hUC,hVC,hCover⟩ := seven_ten_p3_two_isolate_classes ctx hH hAlpha F
  obtain ⟨K⟩ := F.twin_probe ctx hH hAlpha hu hUV hVC hCover
  have hSwap : univ.map F.isolates = sevenTenP3IsolateClass F v ∪ sevenTenP3IsolateClass F u := by
    rw [union_comm,hCover]
  obtain ⟨L⟩ := F.twin_probe ctx hH hAlpha hv hUV.symm hUC hSwap
  have hZ2 := F.twin_residual_card hH hP hu hv hUV K
  obtain ⟨x,hx,hL⟩ := F.twin_endpoint_mate K L 0 (Or.inl rfl)
  obtain ⟨y,hy,hR⟩ := F.twin_endpoint_mate K L 2 (Or.inr rfl)
  by_cases hxy : x = y
  · subst y
    exact p3_shared_endpoint_impossible ctx hH hAlpha F hu hv hUV hUC hVC hCover K L hZ2 hx hL hR
  · have hxA : Bare G (F.path 0) x := (mem_filter.mp (hL.symm ▸ mem_singleton_self x)).2
    have hEnds := F.twin_residual_family_filter hCover hx
    have hLeft : F.path 0 ∈ P.filter (Bare G x) := mem_filter.mpr ⟨F.path_family 0,flipBare hxA⟩
    have hSub : P.filter (Bare G x) ⊆ {F.path 0} := by
      intro t ht
      have ht' := hEnds ht
      rw [mem_insert,mem_singleton] at ht'
      rcases ht' with rfl | rfl
      · exact mem_singleton_self _
      · have h := flipBare (mem_filter.mp ht).2
        exact (hxy (mem_singleton.mp (hR ▸ (show x ∈ (H \ eightTenHighs G H).filter (Bare G (F.path 2)) from
          mem_filter.mpr ⟨(mem_sdiff.mp hx).1,h⟩)))).elim
    have hx1 : bareContacts G (eightTenHighs G H) x = 1 := by
      change (P.filter (Bare G x)).card = 1
      rw [Subset.antisymm hSub (singleton_subset_iff.mpr hLeft),card_singleton]
    have hCount := F.endpoint_mate_high_total hu hv hUV K L hZ2 hx hCover hxA
    dsimp only at hCount
    rw [hx1] at hCount
    obtain ⟨hU,_,hLow,hHigh⟩ := hCount
    exact F.distinct_endpoint_terminal_impossible ctx hH hAlpha hCover hx hy hxy hL hR
      ⟨by omega,by omega⟩ hUC (by omega)

#print axioms seven_ten_p3_four_isolates_impossible
end Erdos151.Order67.RankTwelveCrossing
