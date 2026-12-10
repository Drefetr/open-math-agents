import Order67PEmptyEightMixedNoIsolates
import Order67PEmptyEightMixedMatching

/-! The zero-pair incidence case forces all eight hub contacts into X. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_eight_paired_hubs_card
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hOne : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      bareContacts G H u = 1)
    {m : ℕ}
    (hInc : 2 * m + (∑ x ∈ H \ H.filter (fun y => spokes G H y = 8),
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x) = 8) :
    let U := H.filter (fun y => spokes G H y = 8)
    (U.filter (fun u => bareContacts G U u = 1)).card = 2 * m := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let Pairs := U.filter (fun u => bareContacts G U u = 1)
  have hUH : U ⊆ H := filter_subset _ _
  have hUcard : U.card = 8 := hCount
  have hXeq : X = H \ U := rfl
  have hPart (u : Fin 67) (hu : u ∈ U) :
      bareContacts G U u + bareContacts G X u = 1 := by
    have h := bareContacts_partition (G := G) (I := H) (H := U) u
    rw [inter_eq_right.mpr hUH, ← hXeq] at h
    have huOne := hOne u hu
    omega
  have hUdegree (u : Fin 67) (hu : u ∈ U) : bareContacts G U u ≤ 1 := by
    have := hPart u hu
    omega
  have hPsum : (∑ u ∈ U, bareContacts G U u) = Pairs.card := by
    calc
      (∑ u ∈ U, bareContacts G U u) =
          ∑ u ∈ U, (if u ∈ Pairs then 1 else 0) := by
        apply sum_congr rfl
        intro u hu
        by_cases hp : u ∈ Pairs
        · simp [hp, Pairs, (mem_filter.mp hp).2]
        · have hne : bareContacts G U u ≠ 1 := by
            intro he
            exact hp (mem_filter.mpr ⟨hu, he⟩)
          have hz : bareContacts G U u = 0 := by
            have hle := hUdegree u hu
            omega
          simp [hp, hz]
      _ = Pairs.card := by
        have hsub : Pairs ⊆ U := filter_subset _ _
        simp [inter_eq_right.mpr hsub]
  have hSumPartition :
      (∑ u ∈ U, bareContacts G U u) + (∑ u ∈ U, bareContacts G X u) = U.card := by
    calc
      _ = ∑ u ∈ U, (bareContacts G U u + bareContacts G X u) := by
        rw [sum_add_distrib]
      _ = ∑ u ∈ U, (1 : ℕ) := by
        apply sum_congr rfl
        intro u hu
        exact hPart u hu
      _ = U.card := by simp
  have hLeaf := sum_bareContacts_comm (G := G) X U
  have hTotal : Pairs.card + (∑ x ∈ X, bareContacts G U x) = 8 := by
    calc
      Pairs.card + (∑ x ∈ X, bareContacts G U x) =
          (∑ u ∈ U, bareContacts G U u) + (∑ u ∈ U, bareContacts G X u) := by
        rw [hPsum, ← hLeaf]
      _ = U.card := hSumPartition
      _ = 8 := hUcard
  change 2 * m + (∑ x ∈ X, bareContacts G U x) = 8 at hInc
  change Pairs.card = 2 * m
  omega

open Classical in
theorem noP_eight_zero_pair_incidence_forces_no_hub_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card = 13)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hOne : ∀ u ∈ H.filter (fun y => spokes G H y = 8), bareContacts G H u = 1)
    {m : ℕ} (hm : m = 0)
    (hInc : 2 * m + (∑ x ∈ H \ H.filter (fun y => spokes G H y = 8),
      bareContacts G (H.filter (fun y => spokes G H y = 8)) x) = 8) :
    ∀ a ∈ H.filter (fun y => spokes G H y = 8),
      ∀ b ∈ H.filter (fun y => spokes G H y = 8), ¬ Bare G a b := by
  let U := H.filter (fun y => spokes G H y = 8)
  let Pairs := U.filter (fun u => bareContacts G U u = 1)
  have hUH : U ⊆ H := filter_subset _ _
  have hPairsZero : Pairs.card = 0 := by
    have h : Pairs.card = 2 * m := noP_eight_paired_hubs_card hH hCount hOne hInc
    omega
  intro a ha b hb hab
  have haPair : a ∈ Pairs := by
    apply mem_filter.mpr
    refine ⟨ha, ?_⟩
    have hPos : 0 < bareContacts G U a := by
      apply card_pos.mpr
      exact ⟨b, mem_filter.mpr ⟨hb, hab⟩⟩
    have hMono : bareContacts G U a ≤ bareContacts G H a :=
      card_le_card (filter_subset_filter (Bare G a) hUH)
    rw [hOne a ha] at hMono
    omega
  have hPos : 0 < Pairs.card := card_pos.mpr ⟨a, haPair⟩
  omega

#print axioms noP_eight_paired_hubs_card
#print axioms noP_eight_zero_pair_incidence_forces_no_hub_pair

end Erdos151.Order67.ThirteenHighThirteen
