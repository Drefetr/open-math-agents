import Order67ThirteenHighTwelveNoEightAllNineHighColumns

/-! If the five-spoke high belongs to a terminal, the four six-spoke highs form a matching. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem eight_a_matching_from_five_spoke_selected
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {w : Fin 67}
    (hH : H.card = 13) (hB : ∀ v ∈ H, bareDegree G v = 9) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hw5 : spokes G H w = 5)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = H.filter (fun v => spokes G H v = 6) ∪ {w})
    (hSH : S ⊆ H) (hI : G.IsIndepSet S) (hS6 : S.card = 6) (hwS : w ∈ S)
    (hDef : (∑ v ∈ S, (7 - spokes G H v)) ≤ 2)
    (hCap : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :
    let T := H.filter (fun v => spokes G H v = 6)
    ∀ t ∈ T, bareContacts G T t = 1 := by
  intro T
  let O := H \ S
  have hDelta : (∑ v ∈ S, (7 - spokes G H v)) = 2 := by
    have h := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) hwS
    omega
  have hTS (t : Fin 67) (ht : t ∈ T) : t ∉ S := by
    intro htS
    have ht6 := (mem_filter.mp ht).2
    have hne : t ≠ w := fun h => by rw [h] at ht6; omega
    have h := pair_spoke_deficit_le_sum (G := G) (H := H) htS hwS hne
    omega
  have hCols := all_nine_six_high_saturated_columns hH hB hSp hSH hI hS6 hDelta hCap
  intro t ht
  obtain ⟨htH, ht6⟩ := mem_filter.mp ht
  have htO : t ∈ O := mem_sdiff.mpr ⟨htH, hTS t ht⟩
  have hRow : bareContacts G O t = 1 := by
    have h := bareContacts_selected_add_omitted (G := G) hSH t
    change bareContacts G S t + bareContacts G O t = _ at h
    have h3 := all_nine_bare_degree_cut hB htH
    have h2 := hCols t htO
    omega
  have hEq : T.filter (Bare G t) = O.filter (Bare G t) := by
    apply subset_antisymm
    · intro u hu
      obtain ⟨huT, htu⟩ := mem_filter.mp hu
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp huT).1, hTS u huT⟩, htu⟩
    · intro u hu
      obtain ⟨huO, htu⟩ := mem_filter.mp hu
      have hu7 := all_nine_saturated_omitted_edges_miss_a hB hSH hCols htO huO htu
      have huD : u ∈ H \ H.filter (fun v => spokes G H v = 7) :=
        mem_sdiff.mpr ⟨(mem_sdiff.mp huO).1, fun h => hu7 (mem_filter.mp h).2⟩
      rw [hD] at huD
      have huT : u ∈ T := (mem_union.mp huD).resolve_right (fun h => (mem_sdiff.mp huO).2 (by simpa only [mem_singleton.mp h] using hwS))
      exact mem_filter.mpr ⟨huT, htu⟩
  change (T.filter (Bare G t)).card = 1
  rw [hEq]
  exact hRow

#print axioms eight_a_matching_from_five_spoke_selected
end Erdos151.Order67.RankTwelveCrossing
