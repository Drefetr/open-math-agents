import Order67ThirteenHighTwelveElevenThreeLocalUniqueExternalQuartet

/-! The old neighbor of an external A is A and avoids q. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_unique_hub_external_a_old_neighbor_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x s q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hx : x ∈ (H \ bareRow G u).erase u) (hx9 : bareDegree G x = 9)
    (hx7 : spokes G H x = 7) (hs : s ∈ bareRow G u ∩ H) (hxs : Bare G x s)
    (hq : q ∈ (H \ bareRow G u).erase u) (hq10 : bareDegree G q = 10)
    (hq5 : spokes G H q ≤ 5) :
    bareDegree G s = 9 ∧ spokes G H s = 7 ∧ ¬ Bare G q s := by
  obtain ⟨ J, hJ, hLocal, hJ11, hJ6, huJ, hKeep, hRet, hTotal, hAll, hProfile ⟩ :=
    rank_twelve_eleven_three_unique_hub_external_a_eleven_exact_profile c hH hAlpha hSpokes
      huH hu11 hu3 hUnique hx hx9 hx7 hs hxs hq hq10 hq5
  have hqx : q ≠ x := by intro he; subst q; omega
  have hqJ : q ∈ J := hAll (mem_erase.mpr ⟨ hqx, hq ⟩)
  have hsJ : s ∈ J := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hxs ⟩, (mem_inter.mp hs).2 ⟩)
  have hsq : s ≠ q := by
    intro he
    subst s
    exact (mem_sdiff.mp (mem_of_mem_erase hq)).2 (mem_inter.mp hs).1
  have hsP := hProfile s (mem_erase.mpr ⟨ hsq, mem_inter.mpr ⟨ hsJ, (mem_inter.mp hs).2 ⟩ ⟩)
  refine ⟨ hsP.1, hsP.2, ?_ ⟩
  intro hqs
  exact hJ hqJ hsJ hsq.symm hqs.1

#print axioms rank_twelve_eleven_three_unique_hub_external_a_old_neighbor_profile
end Erdos151.Order67
