import Order67ThirteenHighTwelveNoEightMarkedFourInternal
import Order67ThirteenHighTwelveMaximumProfile

/-! Saturation of a maximum set selecting a five-spoke high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_maximum_five_spoke_saturation
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hpH : p ∈ H) (hpI : p ∈ I) (hp5 : spokes G H p = 5)
    (huH : u ∈ H) (huI : u ∉ I) :
    (∀ x ∈ (I ∩ H).erase p, spokes G H x = 7) ∧
    (∀ y ∈ H \ I, y ≠ u → 2 ≤ bareContacts G (I ∩ H) y) := by
  let T := I ∩ H
  have hpT : p ∈ T := mem_inter.mpr ⟨ hpI, hpH ⟩
  have hUpper := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  change (∑ x ∈ T, (7 - spokes G H x)) ≤ 2 at hUpper
  have hSplit := sum_erase_add T (fun x => 7 - spokes G H x) hpT
  have hRest : (∑ x ∈ T.erase p, (7 - spokes G H x)) = 0 := by omega
  have hOthers : ∀ x ∈ T.erase p, spokes G H x = 7 := by
    intro x hx
    have hTerm := single_le_sum (s := T.erase p) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) hx
    have hs := hSpokes x (mem_inter.mp (mem_of_mem_erase hx)).2
    omega
  have hDelta : (∑ x ∈ T, (7 - spokes G H x)) = 2 := by omega
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ huH, huI ⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I +
    markedShortage G H I u ≤ 5 * I.card + 2 * H.card + T.card at hBudget
  have hDef : spokeDeficit G H I = T.card + ∑ x ∈ T, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ T, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ T, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hDelta, hI12, hH] at hBudget
  have hShort : markedShortage G H I u = 0 := by omega
  refine ⟨ hOthers, ?_ ⟩
  intro y hy hyu
  have hTerm := single_le_sum (s := (H \ I).erase u) (f := fun x => 2 - bareContacts G T x)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ hyu, hy ⟩)
  change 2 - bareContacts G T y ≤ markedShortage G H I u at hTerm
  rw [hShort] at hTerm
  change 2 ≤ bareContacts G T y
  omega

#print axioms rank_twelve_maximum_five_spoke_saturation
end Erdos151.Order67
