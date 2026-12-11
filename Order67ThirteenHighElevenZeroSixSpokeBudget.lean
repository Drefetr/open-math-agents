import Order67ThirteenHighElevenZeroGradeEightNarrow

/-! The six-spoke budget for local sets and bare rows at independence eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage bareRow)

open Classical in
theorem rank_eleven_six_spoke_deficit
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6) :
    spokeDeficit G H I = 2 * (I ∩ H).card + ∑ x ∈ I ∩ H, (6 - spokes G H x) := by
  unfold spokeDeficit
  rw [← show (∑ _x ∈ I ∩ H, (2 : ℕ)) = 2 * (I ∩ H).card by simp [Nat.mul_comm],
    ← sum_add_distrib]
  exact sum_congr rfl fun x hx => by
    have := hSp x (mem_inter.mp hx).2
    omega

open Classical in
theorem rank_eleven_six_spoke_local_eleven_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    let d := ∑ x ∈ I ∩ H, (6 - spokes G H x)
    (I ∩ H).card + d ≤ 7 ∧
    (u ∈ H \ I → (I ∩ H).card + d + bareContacts G (I \ H) u ≤ 7) := by
  intro d
  have hf : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have hd := rank_eleven_six_spoke_deficit (I := I) hSp
  change spokeDeficit G H I = 2 * (I ∩ H).card + d at hd
  constructor
  · have hCap := c.unmarked_budget hI
    omega
  · intro hu
    have hCap := c.marked_budget hI hu
    omega

#print axioms rank_eleven_six_spoke_local_eleven_budget
end Erdos151.Order67
