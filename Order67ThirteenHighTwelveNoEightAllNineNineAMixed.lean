import Order67ThirteenHighTwelveNoEightAllNineExteriorTypes

/-! With nine seven-spoke highs, the exterior cannot contain both five- and six-spoke highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_nine_a_no_mixed_exterior
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hxH : x ∈ H) (hx6 : spokes G H x = 6) (hpH : p ∈ H) (hp5 : spokes G H p = 5)
    (hA9 : (H.filter (fun v => spokes G H v = 7)).card = 9) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  let T := H.filter (fun v => spokes G H v = 6)
  let R := H.filter (fun v => spokes G H v = 5)
  change A.card = 9 at hA9
  obtain ⟨hSplit, hTR, hCounts, ⟨k, hk⟩, hDeg⟩ :=
    rank_twelve_no_eight_all_nine_exterior_types ctx hH hAlpha hSp hB (show 8 ≤ A.card by omega)
  change H \ A = T ∪ R at hSplit
  change Disjoint T R at hTR
  change A.card + T.card + R.card = 13 at hCounts
  change T.card = k + k at hk
  change (∑ v ∈ H, bareContacts G H v) = 2 * A.card + 3 * T.card + 4 * R.card at hDeg
  have hxT : x ∈ T := mem_filter.mpr ⟨hxH, hx6⟩
  have hpR : p ∈ R := mem_filter.mpr ⟨hpH, hp5⟩
  have hxPos := card_pos.mpr (show T.Nonempty from ⟨x, hxT⟩)
  have hpPos := card_pos.mpr (show R.Nonempty from ⟨p, hpR⟩)
  have hT2 : T.card = 2 := by omega
  have hR2 : R.card = 2 := by omega
  have hD4 : (H \ A).card = 4 := by rw [hSplit, card_union_of_disjoint hTR, hT2, hR2]
  have hH32 : (∑ v ∈ H, bareContacts G H v) = 32 := by omega
  have hV6 (v : Fin 67) (hv : v ∈ T) : spokes G H v = 6 := (mem_filter.mp hv).2
  have hV5 (v : Fin 67) (hv : v ∈ R) : spokes G H v = 5 := (mem_filter.mp hv).2
  have hVD3 (v : Fin 67) (hv : v ∈ T) : bareContacts G H v = 3 := by
    have h := all_nine_bare_degree_cut hB (mem_filter.mp hv).1
    rw [hV6 v hv] at h
    omega
  have hVD4 (v : Fin 67) (hv : v ∈ R) : bareContacts G H v = 4 := by
    have h := all_nine_bare_degree_cut hB (mem_filter.mp hv).1
    rw [hV5 v hv] at h
    omega
  have hDefPair {S : Finset (Fin 67)} {u v : Fin 67} (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
      (7 - spokes G H u) + (7 - spokes G H v) ≤ ∑ w ∈ S, (7 - spokes G H w) := by
    have h := sum_le_sum_of_subset_of_nonneg (s := ({u,v} : Finset _)) (t := S)
      (f := fun w => 7 - spokes G H w) (insert_subset hu (singleton_subset_iff.mpr hv)) (fun _ _ _ => Nat.zero_le _)
    rwa [sum_insert (by simp [hne]), sum_singleton] at h
  obtain ⟨q, hq⟩ := card_pos.mp (show 0 < (R.erase p).card from by rw [card_erase_of_mem hpR, hR2]; decide)
  obtain ⟨hqp, hqR⟩ := mem_erase.mp hq
  have hRPair : R = {p,q} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset hpR (singleton_subset_iff.mpr hqR))
    rw [card_pair hqp.symm, hR2]
  have hRAdj (v : Fin 67) (hv : v ∈ R) : ∃ a ∈ A, Bare G v a := by
    have h4 := hVD4 v hv
    have hvD : v ∈ H \ A := hSplit.symm ▸ mem_union_right _ hv
    by_contra! h
    have hs : H.filter (Bare G v) ⊆ (H \ A).erase v := by
      intro w hw
      obtain ⟨hwH, hvw⟩ := mem_filter.mp hw
      exact mem_erase.mpr ⟨hvw.1.ne.symm, mem_sdiff.mpr ⟨hwH, fun ha => h w ha hvw⟩⟩
    have hc := card_le_card hs
    rw [card_erase_of_mem hvD, hD4] at hc
    change bareContacts G H v ≤ 3 at hc
    omega
  have hRAllT {v w : Fin 67} (hv : v ∈ R) (hw : w ∈ R) (hne : v ≠ w) (hPair : R = {v,w}) :
      ∀ t ∈ T, Bare G w t := by
    obtain ⟨a, ha, hva⟩ := hRAdj v hv
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hSH, hI, hS6, _, hKeep, hDef, hCols⟩ :=
      rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
    let O := H \ S
    have hvS : v ∈ S := hKeep (mem_filter.mpr ⟨(mem_filter.mp hv).1, flipBare hva⟩)
    have hW5 := hV5 w hw
    have hV5' := hV5 v hv
    have hwS : w ∉ S := fun h => by have hc := hDefPair hvS h hne; omega
    have hwO : w ∈ O := mem_sdiff.mpr ⟨(mem_filter.mp hw).1, hwS⟩
    have hd2 : (∑ u ∈ S, (7 - spokes G H u)) = 2 := by
      have h := single_le_sum (s := S) (f := fun u => 7 - spokes G H u) (fun _ _ => Nat.zero_le _) hvS
      omega
    have hCols₂ := all_nine_six_high_saturated_columns hH hB hSp hSH hI hS6 hd2 hCols
    have h2 : bareContacts G O w = 2 := by
      have h := bareContacts_selected_add_omitted (G := G) hSH w
      have h4 := hVD4 w hw
      have h2 := hCols₂ w hwO
      change bareContacts G S w + bareContacts G O w = _ at h
      omega
    have hSub : O.filter (Bare G w) ⊆ T := by
      intro u hu
      obtain ⟨huO, hwu⟩ := mem_filter.mp hu
      have hn7 := all_nine_saturated_omitted_edges_miss_a hB hSH hCols₂ hwO huO hwu
      have huD : u ∈ H \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp huO).1, fun h => hn7 (mem_filter.mp h).2⟩
      rw [hSplit] at huD
      exact (mem_union.mp huD).resolve_right fun huR => by
        rw [hPair] at huR
        simp only [mem_insert, mem_singleton] at huR
        exact huR.elim (fun e => (mem_sdiff.mp huO).2 (e.symm ▸ hvS)) (fun e => hwu.1.ne e.symm)
    have hEq : O.filter (Bare G w) = T := eq_of_subset_of_card_le hSub (by change T.card ≤ bareContacts G O w; omega)
    exact fun t ht => (mem_filter.mp (hEq.symm ▸ ht)).2
  have hpAll := hRAllT hqR hpR hqp (by rw [hRPair, pair_comm])
  have hqAll := hRAllT hpR hqR hqp.symm hRPair
  have hNoPQ : ¬ Bare G p q := fun h => h.2 ⟨x, (hpAll x hxT).1.symm, (hqAll x hxT).1.symm⟩
  have hAAdj : ∃ a ∈ A, Bare G x a := by
    by_contra! h
    have hs : H.filter (Bare G x) ⊆ R := by
      intro w hw
      obtain ⟨hwH, hxw⟩ := mem_filter.mp hw
      have hwD : w ∈ H \ A := mem_sdiff.mpr ⟨hwH, fun ha => h w ha hxw⟩
      rw [hSplit] at hwD
      exact (mem_union.mp hwD).resolve_left fun hwT => hxw.2 ⟨p, (hpAll x hxT).1, (hpAll w hwT).1⟩
    have hc := card_le_card hs
    change bareContacts G H x ≤ R.card at hc
    have h3 := hVD3 x hxT
    omega
  obtain ⟨a, ha, hxa⟩ := hAAdj
  obtain ⟨haH, ha7⟩ := mem_filter.mp ha
  obtain ⟨S, hSH, hI, hS6, _, hKeep, hDef, hCols⟩ :=
    rank_twelve_no_eight_all_nine_pure_probe ctx hH hAlpha hSp hB haH ha7
  let O := H \ S
  have hxS := hKeep (mem_filter.mpr ⟨hxH, flipBare hxa⟩)
  have hXDef := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hxS
  have hRO (v : Fin 67) (hv : v ∈ R) : v ∈ O := by
    refine mem_sdiff.mpr ⟨(mem_filter.mp hv).1, ?_⟩
    intro hvS
    have hne : x ≠ v := fun e => disjoint_left.mp hTR hxT (e.symm ▸ hv)
    have he := hDefPair hxS hvS hne
    have hc := hV5 v hv
    omega
  have hRInternal (v : Fin 67) (hv : v ∈ R) : 2 ≤ bareContacts G O v := by
    have h4 := hVD4 v hv
    have hcol := hCols v (hRO v hv)
    have h := bareContacts_selected_add_omitted (G := G) hSH v
    change bareContacts G S v + bareContacts G O v = _ at h
    omega
  have hEight := bare_internal_two_nonadjacent_lower (hRO p hpR) (hRO q hqR) hqp.symm hNoPQ
    (hRInternal p hpR) (hRInternal q hqR)
  have hInt := bareContacts_omitted_degree_sum hI hSH
  rw [hH32, all_nine_high_cut_degree_sum hB hSp hSH, hS6] at hInt
  change (∑ v ∈ O, bareContacts G O v) + _ = _ at hInt
  omega

#print axioms rank_twelve_no_eight_all_nine_nine_a_no_mixed_exterior
end Erdos151.Order67
