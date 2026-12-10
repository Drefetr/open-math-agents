import Order67ThirteenHighTwelveElevenThreeTenFourExclusiveLow

/-! Forty-eight exclusive low spokes conflict with seven further low spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
/-- Eight highs with six exclusive low spokes each cannot coexist with a
distinct seven-spoke high when there are thirteen highs among 67 vertices. -/
theorem rank_twelve_eight_six_exclusive_and_seven_spokes_impossible
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {q : Fin 67}
    (hH13 : H.card = 13) (hS8 : S.card = 8) (hSH : S ⊆ H)
    (hqH : q ∈ H) (hqS : q ∉ S) (hq7 : spokes G H q = 7)
    (hExclusive : ∀ z ∈ S,
      6 ≤ (((univ \ H).filter (Bare G z)).filter (fun l => bareContacts G H l = 1)).card) : False := by
  let L := univ \ H
  let Q := L.filter (Bare G q)
  let F := L.filter (fun l => bareContacts G H l = 1 ∧ ¬ Bare G q l)
  have hL54 : L.card = 54 := by
    change (univ \ H).card = 54
    rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin, hH13]
  have hQ7 : Q.card = 7 := by
    change (L.filter (Bare G q)).card = 7
    change bareContacts G L q = 7
    exact hq7
  have hDisj : Disjoint F Q := by
    apply Finset.disjoint_left.mpr
    intro l hlF hlQ
    exact (mem_filter.mp hlF).2.2 (mem_filter.mp hlQ).2
  have hUnion : F ∪ Q ⊆ L := union_subset (filter_subset _ L) (filter_subset _ L)
  have hF47 : F.card ≤ 47 := by
    have hh := card_le_card hUnion
    rw [card_union_of_disjoint hDisj, hQ7, hL54] at hh
    omega
  have hEach : ∀ z ∈ S, 6 ≤ bareContacts G F z := by
    intro z hz
    have hzH := hSH hz
    have hzq : z ≠ q := fun he => hqS (he ▸ hz)
    let E := (L.filter (Bare G z)).filter (fun l => bareContacts G H l = 1)
    have hSub : E ⊆ F.filter (Bare G z) := by
      intro l hl
      have hl0 := (mem_filter.mp hl).1
      have hlL := (mem_filter.mp hl0).1
      have hzl := (mem_filter.mp hl0).2
      have hOne := (mem_filter.mp hl).2
      have hnq : ¬ Bare G q l := by
        intro hql
        have hlz : Bare G l z := ⟨hzl.1.symm, fun ⟨a, hla, hza⟩ => hzl.2 ⟨a, hza, hla⟩⟩
        have hlq : Bare G l q := ⟨hql.1.symm, fun ⟨a, hla, hqa⟩ => hql.2 ⟨a, hqa, hla⟩⟩
        have hc : (H.filter (Bare G l)).card ≤ 1 := by change bareContacts G H l ≤ 1; omega
        exact hzq ((card_le_one.mp hc) z (mem_filter.mpr ⟨hzH, hlz⟩) q (mem_filter.mpr ⟨hqH, hlq⟩))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hlL, hOne, hnq⟩, hzl⟩
    have hh := card_le_card hSub
    change E.card ≤ bareContacts G F z at hh
    have he := hExclusive z hz
    change 6 ≤ E.card at he
    omega
  have hLow := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hS8] at hLow
  have hPoint : ∀ l ∈ F, bareContacts G S l ≤ 1 := by
    intro l hl
    have hOne := (mem_filter.mp hl).2.1
    have hh := card_le_card (filter_subset_filter (Bare G l) hSH)
    change bareContacts G S l ≤ bareContacts G H l at hh
    omega
  have hHigh := sum_le_sum hPoint
  rw [sum_const, smul_eq_mul, mul_one] at hHigh
  have hSwap := sum_bareContacts_comm (G := G) S F
  omega

#print axioms rank_twelve_eight_six_exclusive_and_seven_spokes_impossible
end Erdos151.Order67
