import Order67ThirteenHighTwelveElevenThreeLocalNoATenProbeBound

/-! A retained eleven cannot carry two sufficiently deficient high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_eleven_retaining_five_omits_two_deficient_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {q s t : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hqH : q ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 5 ≤ bareContacts G (I \ H) q)
    (hsIH : s ∈ I ∩ H) (htIH : t ∈ I ∩ H) (hst : s ≠ t)
    (hs5 : spokes G H s ≤ 5) (ht6 : spokes G H t ≤ 6) : False := by
  have hDef := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes hqH hI hI11 hRet
  have hSub : ({s,t} : Finset (Fin 67)) ⊆ I ∩ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hh := sum_le_sum_of_subset_of_nonneg (s := ({s,t} : Finset (Fin 67))) (t := I ∩ H)
    (f := fun x => 7 - spokes G H x) hSub (fun _ _ _ => Nat.zero_le _)
  simp [hst] at hh
  omega

#print axioms rank_twelve_eleven_retaining_five_omits_two_deficient_highs
end Erdos151.Order67
