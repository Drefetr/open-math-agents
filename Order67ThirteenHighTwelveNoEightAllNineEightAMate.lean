import Order67ThirteenHighTwelveNoEightAllNineEightAMatching

/-! In a terminal choosing a matched six-spoke high, its omitted mate sees the five-spoke high. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem eight_a_omitted_mate_sees_five_spoke_high
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {w t m : Fin 67}
    (hH : H.card = 13) (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card = 8) (hwH : w ∈ H) (hw5 : spokes G H w = 5)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = H.filter (fun v => spokes G H v = 6) ∪ {w})
    (hT4 : (H.filter (fun v => spokes G H v = 6)).card = 4)
    (hMatching : ∀ v ∈ H.filter (fun v => spokes G H v = 6),
      bareContacts G (H.filter (fun v => spokes G H v = 6)) v = 1)
    (htT : t ∈ H.filter (fun v => spokes G H v = 6)) (hmT : m ∈ H.filter (fun v => spokes G H v = 6))
    (htm : Bare G t m) (hSH : S ⊆ H) (hI : G.IsIndepSet S) (hS6 : S.card = 6) (htS : t ∈ S)
    (hDef : (∑ v ∈ S, (7 - spokes G H v)) ≤ 2) (hCap : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) : Bare G m w := by
  let A := H.filter (fun v => spokes G H v = 7)
  let T := H.filter (fun v => spokes G H v = 6)
  let O := H \ S
  let U := O.erase w
  let δ := ∑ v ∈ S, (7 - spokes G H v)
  change H \ A = T ∪ {w} at hD
  change T.card = 4 at hT4
  change ∀ v ∈ T, bareContacts G T v = 1 at hMatching
  change δ ≤ 2 at hDef
  have ht6 := (mem_filter.mp htT).2
  have hm6 := (mem_filter.mp hmT).2
  have hmH := (mem_filter.mp hmT).1
  have htw : t ≠ w := fun h => by rw [h] at ht6; omega
  have hmw : m ≠ w := fun h => by rw [h] at hm6; omega
  have hwS : w ∉ S := by
    intro hwS
    have hc := pair_spoke_deficit_le_sum (G := G) (H := H) htS hwS htw
    change _ ≤ δ at hc
    omega
  have hmS : m ∉ S := fun h => hI htS h htm.1.ne htm.1
  have hwO : w ∈ O := mem_sdiff.mpr ⟨hwH, hwS⟩
  have hmO : m ∈ O := mem_sdiff.mpr ⟨hmH, hmS⟩
  have hmU : m ∈ U := mem_erase.mpr ⟨hmw, hmO⟩
  have hLow : 1 ≤ δ := by
    have h := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) htS
    change _ ≤ δ at h
    omega
  have hmPos : 0 < bareContacts G O m := by
    have h := bareContacts_selected_add_omitted (G := G) hSH m
    change bareContacts G S m + bareContacts G O m = _ at h
    have hc := all_nine_bare_degree_cut hB hmH
    have h2 := hCap m hmO
    omega
  have hUnique {v u t₀ : Fin 67} (hv : v ∈ T) (hu : u ∈ T) (ht₀ : t₀ ∈ T)
      (huB : Bare G v u) (htB : Bare G v t₀) : u = t₀ := by
    have ht₀F : t₀ ∈ T.filter (Bare G v) := mem_filter.mpr ⟨ht₀, htB⟩
    have hEq : T.filter (Bare G v) = {t₀} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr ht₀F)
        (by rw [card_singleton]; exact (hMatching v hv).le)).symm
    exact mem_singleton.mp (hEq ▸ mem_filter.mpr ⟨hu, huB⟩)
  obtain ⟨v, hv⟩ := card_pos.mp hmPos
  obtain ⟨hvO, hmv⟩ := mem_filter.mp hv
  suffices hvw : v = w from hvw ▸ hmv
  by_contra hvw
  by_cases hδ2 : δ = 2
  · have hCols := all_nine_six_high_saturated_columns hH hB hSp hSH hI hS6 hδ2 hCap
    have hv7 := all_nine_saturated_omitted_edges_miss_a hB hSH hCols hmO hvO hmv
    have hvD : v ∈ H \ A := mem_sdiff.mpr ⟨(mem_sdiff.mp hvO).1, fun h => hv7 (mem_filter.mp h).2⟩
    rw [hD] at hvD
    have hvT := (mem_union.mp hvD).resolve_right (fun h => hvw (mem_singleton.mp h))
    have h := hUnique hmT hvT htT hmv (flipBare htm)
    exact (mem_sdiff.mp hvO).2 (h.symm ▸ htS)
  have hδ1 : δ = 1 := by omega
  have hOmit (u : Fin 67) (hu : u ∈ T) (hne : u ≠ t) : u ∈ U := by
    have hu6 := (mem_filter.mp hu).2
    have huw : u ≠ w := fun h => by rw [h] at hu6; omega
    refine mem_erase.mpr ⟨huw, mem_sdiff.mpr ⟨(mem_filter.mp hu).1, ?_⟩⟩
    intro huS
    have h := pair_spoke_deficit_le_sum (G := G) (H := H) huS htS hne
    change _ ≤ δ at h
    omega
  have hSome : (T \ {t,m}).Nonempty := card_pos.mp (by
    have h := card_sdiff_add_card_inter T ({t,m} : Finset _)
    have hc := card_le_card (inter_subset_right : T ∩ {t,m} ⊆ {t,m})
    rw [card_pair htm.1.ne] at hc
    omega)
  obtain ⟨a, ha⟩ := hSome
  obtain ⟨haT, haPair⟩ := mem_sdiff.mp ha
  have hat : a ≠ t := fun h => haPair (h.symm ▸ mem_insert_self _ _)
  have ham : a ≠ m := fun h => haPair (h.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (T.filter (Bare G a)).card from by
    change 0 < bareContacts G T a
    rw [hMatching a haT]
    decide)
  obtain ⟨hbT, hab⟩ := mem_filter.mp hb
  have hbt : b ≠ t := by
    intro e
    have h := hUnique htT haT hmT (flipBare (e ▸ hab)) htm
    exact ham h
  have hbm : b ≠ m := by
    intro e
    have h := hUnique hmT haT htT (flipBare (e ▸ hab)) (flipBare htm)
    exact hat h
  have haU := hOmit a haT hat
  have hbU := hOmit b hbT hbt
  have hSumH : (∑ u ∈ H, bareContacts G H u) = 32 := by
    have h := all_nine_high_cut_degree_sum hB hSp (Subset.rfl : H ⊆ H)
    have hδH : (∑ u ∈ H, (7 - spokes G H u)) = 6 := by
      have he := sum_sdiff (f := fun u => 7 - spokes G H u) (filter_subset _ _ : A ⊆ H)
      have hWNot : w ∉ T := fun h => by have hh := (mem_filter.mp h).2; omega
      have hTSum : (∑ u ∈ T, (7 - spokes G H u)) = 4 := by
        rw [show (∑ u ∈ T, (7 - spokes G H u)) = ∑ _u ∈ T, (1 : ℕ) from sum_congr rfl (by
          intro u hu; rw [(mem_filter.mp hu).2]), sum_const, smul_eq_mul, mul_one, hT4]
      have hASum : (∑ u ∈ A, (7 - spokes G H u)) = 0 := sum_eq_zero fun u hu => by rw [(mem_filter.mp hu).2]; decide
      rw [hD, sum_union (show Disjoint T {w} from by simpa using hWNot), sum_singleton, hTSum, hASum, hw5] at he
      omega
    rw [h, hδH, hH]
  have hInt := bareContacts_omitted_degree_sum hI hSH
  rw [all_nine_high_cut_degree_sum hB hSp hSH, hS6, hSumH] at hInt
  change (∑ u ∈ O, bareContacts G O u) + 2 * (2 * 6 + δ) = 32 at hInt
  rw [hδ1] at hInt
  have hErase := bareContacts_internal_erase_sum (G := G) hwO
  change (∑ u ∈ O, bareContacts G O u) = (∑ u ∈ U, bareContacts G U u) + 2 * bareContacts G O w at hErase
  have hwInternal : 2 ≤ bareContacts G O w := by
    have h := bareContacts_selected_add_omitted (G := G) hSH w
    change bareContacts G S w + bareContacts G O w = _ at h
    have h2 := hCap w hwO
    have hc := all_nine_bare_degree_cut hB hwH
    omega
  have hBound : (∑ u ∈ U, bareContacts G U u) ≤ 2 := by omega
  have haPos : 0 < bareContacts G U a := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbU, hab⟩⟩
  have hbPos : 0 < bareContacts G U b := card_pos.mpr ⟨a, mem_filter.mpr ⟨haU, flipBare hab⟩⟩
  have hOnly := (bare_pair_from_two_internal_incidences haU hbU hab.1.ne haPos hbPos hBound).2
  exact (hOnly m hmU v (mem_erase.mpr ⟨hvw, hvO⟩) hmv).elim (fun h => ham h.1.symm) (fun h => hbm h.1.symm)

#print axioms eight_a_omitted_mate_sees_five_spoke_high
end Erdos151.Order67.RankTwelveCrossing
