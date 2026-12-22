import Order67ThirteenHighTwelveEightTenTerminal

/-! The six retained low spokes of an eight-spoke terminal supply at least four exclusive lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_ten_terminal_exclusive
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hWidth : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) :
    4 + spokeDeficit G H J ≤ (exclusiveLows G H v).card := by
  let S := J ∩ H
  let O := H \ J
  let L := J \ H
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hL6 : L.card = 6 := by
    have h := (card_sdiff_add_card_inter J H).trans hJ12
    change L.card + S.card = 12 at h
    change S.card = 6 at hWidth
    omega
  have hO7 : O.card = 7 := by
    have h := card_sdiff_add_card_inter H J
    rw [inter_comm, hWidth, hH] at h
    change O.card + 6 = 13 at h
    omega
  have hSS : (∑ x ∈ S, spokes G H x) + spokeDeficit G H J = 48 := by
    have hc : (∑ x ∈ S, (spokes G H x + (8 - spokes G H x))) = ∑ _x ∈ S, (8 : ℕ) :=
      sum_congr rfl (fun x hx => by have h := ctx.spokesCap x (mem_inter.mp hx).2; omega)
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hc
    change _ + spokeDeficit G H J = (J ∩ H).card * 8 at hc
    rw [hWidth] at hc
    exact hc
  have hCap := effective_sum_add_low_contacts_to_highs_le (G := G) hJ
    (fun x hx => ctx.lowGrade x (mem_sdiff.mp hx).2)
  change effective G J + (∑ x ∈ O, bareContacts G L x) ≤
    5 * L.card + (∑ x ∈ S, spokes G H x) + 2 * O.card at hCap
  rw [hL6, hO7] at hCap
  have hLAll : (∑ l ∈ L, bareContacts G H l) = ∑ x ∈ O, bareContacts G L x := by
    rw [sum_bareContacts_comm]
    symm
    apply sum_subset sdiff_subset
    intro v hvH hvO
    have hvJ : v ∈ J := by
      by_contra h
      exact hvO (mem_sdiff.mpr ⟨hvH,h⟩)
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro l hl
    obtain ⟨hlL,hvl⟩ := mem_filter.mp hl
    exact hJ hvJ (mem_sdiff.mp hlL).1 hvl.1.ne hvl.1
  have hAll : L ⊆ L.filter (Bare G v) := by
    have hcard : L.card ≤ (L.filter (Bare G v)).card := by
      change L.card ≤ bareContacts G L v
      rw [hL6]
      exact hRet
    exact (eq_of_subset_of_card_le (filter_subset _ _) hcard).ge
  let E := L.filter (fun l => bareContacts G H l = 1)
  let C := L.filter (fun l => bareContacts G H l ≠ 1)
  have hSum : L.card + C.card ≤ ∑ l ∈ L, bareContacts G H l := by
    have hEach (l : Fin 67) (hl : l ∈ L) :
        1 + (if bareContacts G H l ≠ 1 then 1 else 0) ≤ bareContacts G H l := by
      have hPos : 0 < bareContacts G H l :=
        card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,flipBare (mem_filter.mp (hAll hl)).2⟩⟩
      split <;> omega
    have h := sum_le_sum hEach
    rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_one] at h
    exact h
  have hSplit : E.card + C.card = L.card := card_filter_add_card_filter_not (s := L) (fun l => bareContacts G H l = 1)
  have hSub : E ⊆ exclusiveLows G H v := by
    intro l hl
    obtain ⟨hlL,hl1⟩ := mem_filter.mp hl
    have hvl := (mem_filter.mp (hAll hlL)).2
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hlL).2⟩,hvl,?_⟩
    intro q hq hql
    by_contra hn
    have hs : ({q,v} : Finset _) ⊆ H.filter (Bare G l) := insert_subset
      (mem_filter.mpr ⟨hq, flipBare hql⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvH, flipBare hvl⟩))
    have hc := card_le_card hs
    rw [card_pair hn] at hc
    change 2 ≤ bareContacts G H l at hc
    omega
  have hCard := card_le_card hSub
  omega

#print axioms rank_twelve_eight_ten_terminal_exclusive
end Erdos151.Order67
