import Order67ThirteenHighTwelveNoPIsolatedBudget

/-! Express the isolated marked budget in terms of useful crossings. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem rank_twelve_no_p_six_isolated_core
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 6)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hI : G.IsIndepSet I) {u : Fin 67} (hu : u ∈ H)
    (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let X := H \ H.filter (fun y => spokes G H y = 8)
    let s := (I ∩ X).card
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    let C := ∑ y ∈ X \ I, min (bareContacts G (I ∩ H) y) 2
    effective G I + bareContacts G (I \ H) u + s + δ ≤
      5 * I.card + 3 * (I ∩ H).card + 2 + C := by
  intro X s δ C
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  let Y := X \ I
  let τ := ∑ y ∈ Y, (2 - bareContacts G S y)
  have huU : u ∈ U := mem_filter.mpr ⟨hu,hu8⟩
  have huY : u ∉ Y := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 huU
  have hUH : U ⊆ H := filter_subset _ _
  have hX : X.card = 7 := by
    change (H \ U).card = 7
    rw [card_sdiff_of_subset hUH,hH,show U.card = 6 from hCount]
  have hY := card_sdiff_add_card_inter X I
  rw [inter_comm,hX] at hY
  change Y.card + s = 7 at hY
  have hParts : s + (I ∩ U).card = S.card := by
    have hPart := card_sdiff_add_card_inter S U
    have hXEq : S \ U = I ∩ X := by
      ext x
      change x ∈ (I ∩ H) \ U ↔ x ∈ I ∩ (H \ U)
      simp [and_assoc]
    have hUEq : S ∩ U = I ∩ U := by
      ext x
      simp only [S,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    rw [hXEq,hUEq] at hPart
    exact hPart
  have hConst : C + τ = 2 * Y.card := by
    change (∑ y ∈ Y, min (bareContacts G S y) 2) + (∑ y ∈ Y, (2 - bareContacts G S y)) = _
    rw [← sum_add_distrib]
    have hEach (y : Fin 67) :
        min (bareContacts G S y) 2 + (2 - bareContacts G S y) = 2 := by omega
    rw [sum_congr rfl (fun y _ => hEach y),sum_const,smul_eq_mul,Nat.mul_comm]
  have hBudget := rank_twelve_no_p_isolated_marked_budget_with_shortages ctx hH hAlpha hP hIso hI hu huI
  change effective G I + bareContacts G (I \ H) u + δ +
    (∑ y ∈ Y.erase u, (2 - bareContacts G S y)) ≤
      5 * I.card + 2 * (13 - U.card) + 3 * (I ∩ U).card + (if spokes G H u = 8 then 2 else 0) at hBudget
  rw [erase_eq_of_notMem huY,show U.card = 6 from hCount,if_pos hu8] at hBudget
  change effective G I + bareContacts G (I \ H) u + δ + τ ≤
    5 * I.card + 2 * (13 - 6) + 3 * (I ∩ U).card + 2 at hBudget
  change _ ≤ 5 * I.card + 3 * S.card + 2 + C
  omega

#print axioms rank_twelve_no_p_six_isolated_core
end Erdos151.Order67.ThirteenHighThirteen
