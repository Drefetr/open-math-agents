import Order67ThirteenHighTwelveNoEightAllNineTenACounts

/-! Degree-nine high supports with two spoke deficits saturate every omitted high column. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem pair_spoke_deficit_le_sum
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {u v : Fin 67}
    (hu : u ∈ S) (hv : v ∈ S) (hne : u ≠ v) :
    (7 - spokes G H u) + (7 - spokes G H v) ≤ ∑ w ∈ S, (7 - spokes G H w) := by
  have h := sum_le_sum_of_subset_of_nonneg (s := ({u,v} : Finset _)) (t := S)
    (f := fun w => 7 - spokes G H w) (insert_subset hu (singleton_subset_iff.mpr hv)) (fun _ _ _ => Nat.zero_le _)
  rwa [sum_insert (by simp [hne]), sum_singleton] at h

open Classical in
theorem all_nine_bare_degree_cut
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hB : ∀ v ∈ H, bareDegree G v = 9) {v : Fin 67} (hv : v ∈ H) :
    bareContacts G H v + spokes G H v = 9 := by
  have h := (bare_row_cut (G := G) (H := H) v).1
  rwa [(bare_row_cut (G := G) (H := H) v).2, hB v hv] at h

open Classical in
theorem all_nine_high_cut_degree_sum
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hSH : S ⊆ H) :
    (∑ v ∈ S, bareContacts G H v) = 2 * S.card + ∑ v ∈ S, (7 - spokes G H v) := by
  have he : (∑ v ∈ S, bareContacts G H v) = ∑ v ∈ S, (2 + (7 - spokes G H v)) := by
    apply sum_congr rfl
    intro v hv
    have h := all_nine_bare_degree_cut hB (hSH hv)
    have hs := hSp v (hSH hv)
    omega
  rw [he, sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm S.card 2]

open Classical in
theorem all_nine_six_high_saturated_columns
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hH : H.card = 13) (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hSH : S ⊆ H) (hI : G.IsIndepSet S) (hS : S.card = 6)
    (hDef : (∑ v ∈ S, (7 - spokes G H v)) = 2)
    (hCap : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :
    ∀ v ∈ H \ S, bareContacts G S v = 2 := by
  have hSum := all_nine_high_cut_degree_sum hB hSp hSH
  have he : (∑ v ∈ H \ S, bareContacts G S v) = ∑ _v ∈ H \ S, (2 : ℕ) := by
    rw [sum_outside_contacts hI, hSum, hDef, hS, sum_const, smul_eq_mul, card_sdiff_of_subset hSH, hH, hS]
  exact (sum_eq_sum_iff_of_le hCap).mp he

open Classical in
theorem bareContacts_selected_add_omitted
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} (hSH : S ⊆ H) (v : Fin 67) :
    bareContacts G S v + bareContacts G (H \ S) v = bareContacts G H v := by
  have he := bareContacts_union_disjoint (G := G)
    (show Disjoint S (H \ S) from disjoint_left.mpr (fun _ hv ho => (mem_sdiff.mp ho).2 hv)) v
  simpa only [union_sdiff_of_subset hSH] using he.symm

open Classical in
theorem all_nine_saturated_omitted_edges_miss_a
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hB : ∀ v ∈ H, bareDegree G v = 9) (hSH : S ⊆ H)
    (hCols : ∀ v ∈ H \ S, bareContacts G S v = 2)
    {u v : Fin 67} (hu : u ∈ H \ S) (hv : v ∈ H \ S) (he : Bare G u v) :
    spokes G H v ≠ 7 := by
  intro h
  have hvH := (mem_sdiff.mp hv).1
  have heq := all_nine_bare_degree_cut hB hvH
  have hSum := bareContacts_selected_add_omitted (G := G) hSH v
  have h2 := hCols v hv
  have hPos : 0 < bareContacts G (H \ S) v := card_pos.mpr ⟨u, mem_filter.mpr ⟨hu, flipBare he⟩⟩
  omega

open Classical in
theorem bare_internal_two_nonadjacent_lower
    {G : SimpleGraph (Fin 67)} {O : Finset (Fin 67)} {p q : Fin 67}
    (hp : p ∈ O) (hq : q ∈ O) (hpq : p ≠ q) (hNo : ¬ Bare G p q)
    (hp2 : 2 ≤ bareContacts G O p) (hq2 : 2 ≤ bareContacts G O q) :
    8 ≤ ∑ v ∈ O, bareContacts G O v := by
  let R : Finset (Fin 67) := {p,q}
  have hR : R ⊆ O := insert_subset hp (singleton_subset_iff.mpr hq)
  have hZero (v : Fin 67) (hv : v ∈ R) : bareContacts G R v = 0 := by
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro w hw he
    simp only [R, mem_insert, mem_singleton] at hv hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact he.1.ne (hv.trans hw.symm)
    · exact hNo (hv ▸ hw ▸ he)
    · exact hNo (flipBare (hv ▸ hw ▸ he))
    · exact he.1.ne (hv.trans hw.symm)
  have hCross : (∑ v ∈ R, bareContacts G O v) = ∑ v ∈ O \ R, bareContacts G R v := by
    rw [sum_bareContacts_comm (O \ R) R]
    apply sum_congr rfl
    intro v hv
    have h := bareContacts_selected_add_omitted (G := G) hR v
    rwa [hZero v hv, zero_add, eq_comm] at h
  have hR4 : (∑ v ∈ R, bareContacts G O v) ≥ 4 := by
    change (∑ v ∈ ({p,q} : Finset _), bareContacts G O v) ≥ 4
    rw [sum_insert (by simp [hpq]), sum_singleton]
    omega
  have hRest := sum_le_sum (s := O \ R) (f := bareContacts G R) (g := bareContacts G O)
    (fun v _ => card_le_card (filter_subset_filter _ hR))
  have hTotal := sum_sdiff (f := bareContacts G O) hR
  omega

#print axioms all_nine_six_high_saturated_columns
end Erdos151.Order67.RankTwelveCrossing
