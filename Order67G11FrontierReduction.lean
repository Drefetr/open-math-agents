import Order67G11FrontierWeights
import Order67G11TwentyFivePhysical
import Order67G11TwentyFiveRequirements
import Order67G11Surge

/-! With at least 25 highs, the live population is inside the first
range of the deletion table. The degree prices permit the first requirement in each band. -/
namespace Erdos151.Order67.G11.Frontier
open Finset SimpleGraph Generalisation12.Luna G11Core TwentyFive
open scoped Classical

theorem large_requirement_rows (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : 25 ≤ Erdos151.Order67.highCount G) (ne : (live G univ).Nonempty)
    (large : 15 < poolExcess G) :
    ∃ r ∈ [reqM0,reqN0,reqL0,reqE0], TwentyThree.Satisfied G X r.row := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  by_cases big : 100 ≤ poolEnergy G
  · refine ⟨reqE0, by simp, ?_⟩
    simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqE0]
    omega
  have pop : (live G univ).card ≤ 42 := by
    have := live_card_add_le G univ
    have := energy_high G hd
    omega
  have legal := Tide.initial hd le_rfl ne (by omega) (by omega)
  have upper := excess_le_pool G
  have init : Tide.Initial (live G univ).card (poolExcess G)
      (poolShortfall G) (densePool G univ).card := by
    have dense := Flow.excess_cap hd
    have active := card_le_card (show densePool G univ ⊆ live G univ from sdiff_subset)
    obtain ⟨_,mass,ed,_,dt⟩ := pool_caps G hd ne
    rw [pool_mass_eq] at mass
    have := pool_add G
    have := legal.low
    have := legal.minimum
    have := legal.density
    have := legal.contacts
    unfold Tide.Initial
    omega
  obtain ⟨v,quoted,a,b,c⟩ := Surge.first_reach Surge.all_covered Tide.all_covered init pop (by omega)
  rw [pool_add] at a b c
  have paid : 3*v ≤ Flow.afterLeaves X :=
    Nat.le_sub_of_add_le (Tide.solve h4 cap X le_rfl (Tide.win_closed _) legal (quoted _ upper legal))
  by_cases first : poolExcess G ≤ 27
  · have := a first
    refine ⟨reqM0, by simp, ?_⟩
    simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqM0]
    omega
  by_cases medium : poolExcess G ≤ 49
  · have := b (by omega) medium
    refine ⟨reqN0, by simp, ?_⟩
    simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqN0]
    omega
  have := c (by omega)
  refine ⟨reqL0, by simp, ?_⟩
  simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqL0]
  omega

theorem large_requirement (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : 25 ≤ Erdos151.Order67.highCount G) (ne : (live G univ).Nonempty)
    (odd : Pair.total G .odd ≤ 60) (large : 15 < poolExcess G) :
    ∃ r ∈ [reqM0,reqN0,reqL0,reqE0], TwentyFive.Satisfied G X r := by
  obtain ⟨r,hr,paid⟩ := large_requirement_rows G X h4 cap hc ne large
  refine ⟨r,hr,paid,?_,?_,?_⟩ <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr <;>
    rcases hr with rfl|rfl|rfl|rfl <;>
    simp [reqM0,reqN0,reqL0,reqE0,odd]

theorem one_requirement (G : SimpleGraph (Fin 67)) (X : ∀ v, SharedRoot G v 13)
    (h4 : G.CliqueFree 4)
    (cap : ∀ S, Erdos151.Order67.Safe G S → S.card ≤ 13)
    (hc : 25 ≤ Erdos151.Order67.highCount G) (ne : (live G univ).Nonempty)
    (few : Erdos151.Order67.highCount G + 13 * (Band.heavySet G).card ≤ 53) :
    ∃ r ∈ [reqW0,reqNO0,reqM0,reqN0,reqL0,reqE0], TwentyFive.Satisfied G X r := by
  have hd (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
  have triangle := total_le G .triangle
    (fun v => Pair.Shape.upper _ (Surge.bare_bound hd v))
  by_cases tiny : poolExcess G ≤ 15
  · obtain ⟨lo,both,e,le,_,hit|miss⟩ := Surge.small h4 cap X ne tiny
    · obtain ⟨_,paid,_⟩ := hit
      refine ⟨reqW0, by simp, ?_⟩
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqW0] <;>
        omega
    · obtain ⟨none,paid,_⟩ := miss
      refine ⟨reqNO0, by simp, ?_⟩
      simp [TwentyThree.Satisfied,Requirement.row,TwentyThree.Requirement.evaluate,reqNO0,none] <;>
        omega
  have odd := total_le G .odd (fun v => Pair.Shape.upper _ (Surge.bare_bound hd v))
  obtain ⟨r,hr,req⟩ := large_requirement G X h4 cap hc ne (by omega) (by omega)
  exact ⟨r,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr),req⟩

#print axioms large_requirement_rows
#print axioms large_requirement
#print axioms one_requirement
end Erdos151.Order67.G11.Frontier
