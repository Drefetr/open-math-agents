import Order67ThirteenHighTwelveNoEightAllNineSevenATypes

/-! The deficit in the omitted high columns bounds the departure from their exterior degrees. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem seven_a_exterior_pressure
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)}
    (hH : H.card = 13) (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hSH : S ⊆ H) (hI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hCols : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) :
    let A := H.filter (fun v => spokes G H v = 7)
    let D := H \ A
    let U := S ∩ D
    let z (v : Fin 67) := 7 - spokes G H v
    (∑ v ∈ U, z v) +
      (∑ v ∈ D \ U, ((bareContacts G (D \ U) v - z v) + (z v - bareContacts G (D \ U) v))) ≤ 2 := by
  intro A D U z
  let E := D \ U
  let B := A \ S
  let O := H \ S
  let g (v : Fin 67) := 2 - bareContacts G S v
  have hAH : A ⊆ H := filter_subset _ _
  have hUS : U ⊆ S := inter_subset_left
  have hSout : O.card = 7 := by
    change (H \ S).card = 7
    rw [card_sdiff_of_subset hSH, hH, hS6]
  have hEB : E ∪ B = O := by
    ext v
    change v ∈ ((H \ A) \ (S ∩ (H \ A))) ∪ (A \ S) ↔ v ∈ H \ S
    simp only [mem_union, mem_sdiff, mem_inter]
    constructor
    · rintro (⟨⟨hvH, hvA⟩, h⟩ | ⟨hvA, hvS⟩)
      · exact ⟨hvH, fun hvS => h ⟨hvS, hvH, hvA⟩⟩
      · exact ⟨hAH hvA, hvS⟩
    · intro ⟨hvH, hvS⟩
      by_cases hvA : v ∈ A
      · exact Or.inr ⟨hvA, hvS⟩
      · exact Or.inl ⟨⟨hvH, hvA⟩, fun h => hvS h.1⟩
  have hDisEB : Disjoint E B := disjoint_left.mpr fun v hv hb =>
    (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_sdiff.mp hb).1
  have hEO : E ⊆ O := fun v hv => hEB ▸ mem_union_left _ hv
  have hBO : B ⊆ O := fun v hv => hEB ▸ mem_union_right _ hv
  have hDegree (v : Fin 67) (hv : v ∈ H) : bareContacts G H v = 2 + z v := by
    have hc := all_nine_bare_degree_cut hB hv
    have h7 := hSp v hv
    change _ = 2 + (7 - spokes G H v)
    omega
  have hPart (v : Fin 67) :
      bareContacts G H v = bareContacts G S v + bareContacts G E v + bareContacts G B v := by
    have hh := bareContacts_partition (G := G) (I := H) (H := S) v
    rw [inter_eq_right.mpr hSH] at hh
    have hp := bareContacts_union_disjoint (G := G) hDisEB v
    rw [hEB] at hp
    change bareContacts G (H \ S) v = _ at hp
    omega
  have hDiff (v : Fin 67) (hv : v ∈ E) :
      (bareContacts G E v - z v) + (z v - bareContacts G E v) ≤ g v + bareContacts G B v := by
    have h := hPart v
    have hh := hDegree v (mem_sdiff.mp (hEO hv)).1
    have hc := hCols v (hEO hv)
    change _ ≤ 2 - bareContacts G S v + bareContacts G B v
    omega
  have hBDegree (v : Fin 67) (hv : v ∈ B) : bareContacts G E v ≤ g v := by
    have h := hPart v
    have hv7 := (mem_filter.mp (mem_sdiff.mp hv).1).2
    have hh := all_nine_bare_degree_cut hB (mem_sdiff.mp (hBO hv)).1
    change _ ≤ 2 - bareContacts G S v
    omega
  have hUp : (∑ v ∈ E, ((bareContacts G E v - z v) + (z v - bareContacts G E v))) ≤
      (∑ v ∈ E, g v) + ∑ v ∈ B, bareContacts G E v := by
    rw [← sum_bareContacts_comm (G := G) E B, ← sum_add_distrib]
    exact sum_le_sum hDiff
  have hUpB := sum_le_sum hBDegree
  have hOG : (∑ v ∈ E, g v) + (∑ v ∈ B, g v) = ∑ v ∈ O, g v := by
    rw [← sum_union hDisEB, hEB]
  have hSelected : (∑ v ∈ S, bareContacts G H v) = 12 + ∑ v ∈ U, z v := by
    rw [show (∑ v ∈ S, bareContacts G H v) = ∑ v ∈ S, (2 + z v) from
      sum_congr rfl (fun v hv => hDegree v (hSH hv)), sum_add_distrib, sum_const, smul_eq_mul, hS6]
    have hzero : (∑ v ∈ S \ U, z v) = 0 := sum_eq_zero fun v hv => by
      obtain ⟨hvS, hvU⟩ := mem_sdiff.mp hv
      have hvA : v ∈ A := by
        by_contra hn
        exact hvU (mem_inter.mpr ⟨hvS, mem_sdiff.mpr ⟨hSH hvS, hn⟩⟩)
      change 7 - spokes G H v = 0
      rw [(mem_filter.mp hvA).2]
    have hs := sum_sdiff (f := z) hUS
    omega
  have hSmall (v : Fin 67) (hv : v ∈ O) : bareContacts G S v - 2 = 0 := by
    have h := hCols v hv
    omega
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S O
  rw [sum_eq_zero hSmall, add_zero, hSout] at hBalance
  have hCross : (∑ v ∈ O, bareContacts G S v) = ∑ v ∈ S, bareContacts G H v := sum_outside_contacts (H := H) hI
  change _ + (∑ v ∈ O, g v) = _ at hBalance
  change (∑ v ∈ U, z v) + (∑ v ∈ E, ((bareContacts G E v - z v) + (z v - bareContacts G E v))) ≤ 2
  omega

#print axioms seven_a_exterior_pressure
end Erdos151.Order67.RankTwelveCrossing
