import Order67ThirteenHighTwelveSevenElevenTerminal

/-! A seven-spoke degree-eleven terminal selects four eight-spoke tens and two peers. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit bareRow)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_seven_eleven_terminal_types
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hJ12 : J.card = 12) (hS6 : (J ∩ H).card = 6)
    (hDef : spokeDeficit G H J = 2) (hRaw : (∑ x ∈ J, bareDegree G x) = 92) :
    let S := J ∩ H
    let P := eightTenHighs G H
    let Q := H.filter (fun x => bareDegree G x = 11 ∧ spokes G H x = 7)
    S ⊆ P ∪ Q ∧ (S ∩ P).card = 4 ∧ (S ∩ Q).card = 2 := by
  intro S P Q
  let w (x : Fin 67) := 8 - spokes G H x
  let cap (x : Fin 67) := 10 + w x
  have hL6 : (J \ H).card = 6 := by
    have h := (card_sdiff_add_card_inter J H).trans hJ12
    omega
  have hCost (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ cap x := by
    have hb := ctx.grade_add_spokes_le_eighteen (hAlpha ▸ (by decide : 12 ≤ 13)) (mem_inter.mp hx).2
    have hc := ctx.spokesCap x (mem_inter.mp hx).2
    change _ ≤ 10 + (8 - spokes G H x)
    omega
  have hD : (∑ x ∈ S, w x) = 2 := hDef
  have hC : (∑ x ∈ S, cap x) = 62 := by
    change (∑ x ∈ S, (10 + w x)) = 62
    rw [sum_add_distrib,sum_const,smul_eq_mul,hD]
    change (J ∩ H).card * 10 + 2 = 62
    rw [hS6]
  have hLo := ctx.raw_partition_bound J
  rw [hRaw,hL6] at hLo
  have hExact := sum_le_sum hCost
  change (∑ x ∈ S, bareDegree G x) ≤ _ at hExact
  rw [hC] at hExact
  have hFull : (∑ x ∈ S, bareDegree G x) = ∑ x ∈ S, cap x := by
    rw [hC]
    change 92 ≤ 5 * 6 + ∑ x ∈ S, bareDegree G x at hLo
    omega
  have hSat (x : Fin 67) (hx : x ∈ S) : bareDegree G x = cap x := by
    by_contra hn
    have hxCap := hCost x hx
    have hRest := sum_le_sum (s := S.erase x) (f := bareDegree G) (g := cap)
      (fun y hy => hCost y (mem_of_mem_erase hy))
    have h1 := sum_erase_add S (bareDegree G) hx
    have h2 := sum_erase_add S cap hx
    omega
  have hTypes (x : Fin 67) (hx : x ∈ S) : (bareDegree G x = 10 ∧ spokes G H x = 8) ∨
      (bareDegree G x = 11 ∧ spokes G H x = 7) := by
    have hxH := (mem_inter.mp hx).2
    have hc := ctx.spokesCap x hxH
    have ht := single_le_sum (s := S) (f := w) (fun _ _ => Nat.zero_le _) hx
    have hb := hSat x hx
    change bareDegree G x = 10 + (8 - spokes G H x) at hb
    rw [hD] at ht
    change 8 - spokes G H x ≤ 2 at ht
    by_cases h : spokes G H x ≤ 6
    · have h12 : bareDegree G x = 12 := by omega
      have hh := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hxH h12
      omega
    · omega
  have hS : S ⊆ P ∪ Q := fun x hx => by
    have hxH := (mem_inter.mp hx).2
    rcases hTypes x hx with ⟨h10,h8⟩ | ⟨h11,h7⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨hxH,h8,h10⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hxH,h11,h7⟩)
  have hCount : (S ∩ Q).card = 2 := by
    have he : ∑ x ∈ S, w x = ∑ x ∈ S, (if x ∈ Q then 1 else 0) := by
      apply sum_congr rfl
      intro x hx
      rcases hTypes x hx with ⟨h10,h8⟩ | ⟨h11,h7⟩
      · have hn : x ∉ Q := fun hm => by have hh := (mem_filter.mp hm).2.1; omega
        simp [w, h8, hn]
      · have hm : x ∈ Q := mem_filter.mpr ⟨(mem_inter.mp hx).2, h11,h7⟩
        simp [w, h7, hm]
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one, hD] at he
    exact (show 2 = (S ∩ Q).card from he).symm
  have hDisj : Disjoint (S ∩ P) (S ∩ Q) := disjoint_left.mpr fun x hP hQ => by
    have h10 := (mem_filter.mp (mem_inter.mp hP).2).2.2
    have h11 := (mem_filter.mp (mem_inter.mp hQ).2).2.1
    omega
  have he : (S ∩ P) ∪ (S ∩ Q) = S := by rw [← inter_union_distrib_left, inter_eq_left.mpr hS]
  have hc := card_union_of_disjoint hDisj
  rw [he,hCount] at hc
  change S.card = 6 at hS6
  exact ⟨hS, by omega, hCount⟩

#print axioms rank_twelve_seven_eleven_terminal_types
end Erdos151.Order67
