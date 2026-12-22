import Order67ThirteenHighTwelveElevenThreeLocalNoATenExternalEight

/-! Eleven-set spoke deficit with four retained low contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_eleven_retaining_four_deficit_le_three
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hvH : v ∈ H)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hRet : 4 ≤ bareContacts G (I \ H) v) :
    (∑ w ∈ I ∩ H, (7 - spokes G H w)) ≤ 3 := by
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hLocal : OrdinaryLocal G I :=
    retained_contacts_local_of_successor_cap hvH hI (k := 2) (by omega)
      (fun J hJ hJsize hvJ => thirteen_high_twelve_retained_contacts_le_two c hH hAlpha
        hSpokes hJ (by omega) hvJ)
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨hvH, hvI⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + (I ∩ H).card at hBudget
  have hDef : spokeDeficit G H I = (I ∩ H).card + ∑ x ∈ I ∩ H, (7 - spokes G H x) := by
    unfold spokeDeficit
    calc
      _ = ∑ x ∈ I ∩ H, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have h := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI11, hH, hDef] at hBudget
  omega

#print axioms rank_twelve_eleven_retaining_four_deficit_le_three
end Erdos151.Order67
