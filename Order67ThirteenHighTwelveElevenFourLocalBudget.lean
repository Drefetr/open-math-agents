import Order67ThirteenHighTwelveElevenFourNeighborGrade

/-! Budget and crossing constraints for a local (11,4) bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- A local (11,4) row has deficit at most four, high-grade sum at least 68,
and at least four plus its deficit capped high crossings to the four externals. -/
theorem rank_twelve_eleven_four_local_row_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu4 : spokes G H u = 4) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 ∧
    63 ≤ ∑ x ∈ S, bareDegree G x ∧
    7 + (∑ x ∈ S, (7 - spokes G H x)) ≤
      ∑ x ∈ W, min (bareContacts G S x) 2 := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hB11 : B.card = 11 := (bare_row_card u).trans hu11
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hS7 : S.card = 7 := by omega
  have hOutside : (H \ B).card = 6 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hS7, hH] at hc
    omega
  have hW5 : W.card = 5 := by
    change ((H \ B).erase u).card = 5
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨huH, huB⟩), hOutside]
  have hRet : bareContacts G (B \ H) u = 4 := by
    have he : bareContacts G (B \ H) u = spokes G H u := by
      unfold bareContacts spokes ElevenHighThirteen.lows
      congr 1
      ext x
      simp only [B, bareRow, mem_filter, mem_sdiff, mem_univ, true_and]
      tauto
    omega
  have hAll : bareContacts G B u = 11 := by
    change (B.filter (Bare G u)).card = 11
    have he : B.filter (Bare G u) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB11]
  have hLocal := rank_twelve_eleven_four_bare_row_local c hH hAlpha hSpokes huH hu11 (by omega)
  have hFloor : 74 ≤ effective G B := effective_floor_at_local_eleven c.fourFree c.no14 hB hLocal hB11
  have hBudget := c.marked_budget hB (mem_sdiff.mpr ⟨huH, huB⟩)
  change effective G B + bareContacts G (B \ H) u + spokeDeficit G H B +
    markedShortage G H B u ≤ 5 * B.card + 2 * H.card + (B ∩ H).card at hBudget
  have hDef : spokeDeficit G H B = S.card + ∑ x ∈ S, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ S, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ S, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  have hShort : markedShortage G H B u = ∑ x ∈ W, (2 - bareContacts G S x) := rfl
  rw [hRet, hB11, hH, hDef, hS7, hShort] at hBudget
  have hMin : (∑ x ∈ W, min (bareContacts G S x) 2) +
      (∑ x ∈ W, (2 - bareContacts G S x)) = 10 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ W, (2 : ℕ) := by
        apply sum_congr rfl
        intro x hx
        omega
      _ = 10 := by simp [hW5]
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huB⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  change (∑ x ∈ S, (7 - spokes G H x)) ≤ 3 ∧
    63 ≤ ∑ x ∈ S, bareDegree G x ∧
    7 + (∑ x ∈ S, (7 - spokes G H x)) ≤ ∑ x ∈ W, min (bareContacts G S x) 2
  omega

#print axioms rank_twelve_eleven_four_local_row_budget
end Erdos151.Order67
