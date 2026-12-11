import Order67ThirteenHighTwelveEightTenExclusive

/-! An eight-spoke ten terminal selects at least four other eight-spoke tens when seven-spoke elevens are absent. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_eight_ten_terminal_grade_cap
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hNoQ : ∀ t ∈ H, bareDegree G t = 11 → spokes G H t ≠ 7)
    (hDef : spokeDeficit G H J ≤ 2) (hx : x ∈ J ∩ H) :
    bareDegree G x ≤ 9 + (8 - spokes G H x) + (if x ∈ eightTenHighs G H then 1 else 0) := by
  have hxH := (mem_inter.mp hx).2
  have hc := ctx.spokesCap x hxH
  have hb := (bare_degree_le_independence_number G x).trans hAlpha.le
  have hw := single_le_sum (s := J ∩ H) (f := fun t => 8 - spokes G H t) (fun _ _ => Nat.zero_le _) hx
  change 8 - spokes G H x ≤ spokeDeficit G H J at hw
  have h18 := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) hxH
  by_cases hxP : x ∈ eightTenHighs G H
  · obtain ⟨_,hx8,hx10⟩ := mem_filter.mp hxP
    simp [hx10,hx8,hxP]
  · have hNo : ¬ (bareDegree G x = 10 ∧ spokes G H x = 8) :=
      fun ⟨hx10,hx8⟩ => hxP (mem_filter.mpr ⟨hxH,hx8,hx10⟩)
    have hNo11 : ¬ (bareDegree G x = 11 ∧ spokes G H x = 7) := fun ⟨h1,h2⟩ => hNoQ x hxH h1 h2
    have hNo12 : bareDegree G x ≠ 12 := fun h => by
      have hh := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h
      omega
    simp only [if_neg hxP,add_zero]
    omega

open Classical in
theorem rank_twelve_eight_ten_terminal_p_count
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7)
    (hvH : v ∈ H) (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) v) (hTotal : 8 ≤ bareContacts G J v) :
    let P := eightTenHighs G H
    4 ≤ (J ∩ P).card ∧ 6 ≤ (J ∩ P).card + spokeDeficit G H J ∧ spokeDeficit G H J ≤ 2 := by
  intro P
  let S := J ∩ H
  let w (x : Fin 67) := 8 - spokes G H x
  let isP (x : Fin 67) := if x ∈ P then (1 : ℕ) else 0
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hFloor : 84 ≤ effective G J := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hJ
    (ordinary_local_of_maximum_independent hJ (hJ12.trans hAlpha.symm)) hJ12
  have hBudget := ctx.marked_budget hJ (mem_sdiff.mpr ⟨hvH,hvJ⟩)
  rw [hH,hJ12,hJ6] at hBudget
  have hDef : spokeDeficit G H J ≤ 2 := by omega
  have hS (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 9 + w x + isP x :=
    rank_twelve_eight_ten_terminal_grade_cap ctx hH hAlpha hNoQ hDef hx
  have hs : (∑ x ∈ S, isP x) = (J ∩ P).card := by
    have hP : P ⊆ H := filter_subset _ _
    have he : S.filter (fun x => x ∈ P) = J ∩ P := by
      ext x
      simp only [S, mem_filter, mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun ⟨hj,hp⟩ => ⟨⟨hj,hP hp⟩,hp⟩⟩
    change (∑ x ∈ S, (if x ∈ P then (1 : ℕ) else 0)) = _
    rw [← sum_filter,he,sum_const,smul_eq_mul,mul_one]
  have hTop := sum_le_sum hS
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,hs] at hTop
  change (∑ x ∈ S, bareDegree G x) ≤ (J ∩ H).card * 9 + spokeDeficit G H J + (J ∩ P).card at hTop
  rw [hJ6] at hTop
  have hCap := ctx.raw_partition_bound J
  change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + ∑ x ∈ S, bareDegree G x at hCap
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvJ⟩)
  have hSize := (card_sdiff_add_card_inter J H).trans hJ12
  exact ⟨by omega,by omega,hDef⟩

#print axioms rank_twelve_eight_ten_terminal_p_count
end Erdos151.Order67
